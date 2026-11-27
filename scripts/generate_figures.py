#!/usr/bin/env python3
"""
Generate exact vector TikZ coefficient-profile plots for the three explicit
unimodality counterexamples (Theorems 1, 2(a), and 2(b)) directly from the
zero-float arbitrary-precision integer spectra computed by verify_all.py.

Output: paper/fig_profiles.tex (pure 7-bit ASCII LaTeX/TikZ, zero binary assets).
"""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import verify_all as va


def make_panel_tikz(
    title: str,
    subtitle: str,
    coeffs: list[int],
    k1: int,
    k2: int,
    k3: int,
    k_lo: int,
    k_hi: int,
    y_lo: float,
    y_hi: float,
    yticks: list[float],
    xticks: list[int],
    global_is_left: bool,
    width_cm: float = 4.65,
    height_cm: float = 3.55,
) -> str:
    v2 = coeffs[k2]

    def ratio(k: int) -> float:
        # Exact integer-scaled ratio to 8 decimal places for plotting coordinates
        scaled = (coeffs[k] * (10 ** 8)) // v2
        return scaled / 1e8

    def tx(k: float) -> float:
        return (k - k_lo) / (k_hi - k_lo) * width_cm

    def ty(y: float) -> float:
        return (y - y_lo) / (y_hi - y_lo) * height_cm

    r1 = ratio(k1)
    r2 = 1.0
    r3 = ratio(k3)

    # Filter points inside [y_lo, y_hi] (clip to y_lo if below)
    pts = []
    for k in range(k_lo, k_hi + 1):
        rk = ratio(k)
        if rk >= y_lo - 0.002:
            rk_clamped = max(y_lo, min(y_hi, rk))
            pts.append(f"({tx(k):.3f},{ty(rk_clamped):.3f})")

    lines = []
    lines.append(r"\begin{tikzpicture}[font=\scriptsize]")
    # Plot box & light grid
    lines.append(f"  \\draw[black!12, thin] (0,0) rectangle ({width_cm:.2f},{height_cm:.2f});")
    for yv in yticks:
        yy = ty(yv)
        style = "black!45, densely dashed, thin" if abs(yv - 1.0) < 1e-9 else "black!10, very thin"
        lines.append(f"  \\draw[{style}] (0,{yy:.3f}) -- ({width_cm:.2f},{yy:.3f});")
        lines.append(f"  \\draw[black!70] (0,{yy:.3f}) -- (-0.08,{yy:.3f}) node[left, inner sep=1.5pt] {{{yv:.2f}}};")
    for xv in xticks:
        xx = tx(xv)
        lines.append(f"  \\draw[black!10, very thin] ({xx:.3f},0) -- ({xx:.3f},{height_cm:.2f});")
        lines.append(f"  \\draw[black!70] ({xx:.3f},0) -- ({xx:.3f},-0.08) node[below, inner sep=1.5pt] {{{xv}}};")

    # Axes frame
    lines.append(f"  \\draw[black!80, semithick] (0,0) -- ({width_cm:.2f},0);")
    lines.append(f"  \\draw[black!80, semithick] (0,0) -- (0,{height_cm:.2f});")

    # Vertical guides at k1, k2, k3
    for kv, rv, col in [(k1, r1, "blue!55!black"), (k2, r2, "red!70!black"), (k3, r3, "blue!55!black")]:
        lines.append(f"  \\draw[{col}, dotted, thin] ({tx(kv):.3f},0) -- ({tx(kv):.3f},{ty(rv):.3f});")

    # Main exact curve
    path_str = " -- ".join(pts)
    lines.append(f"  \\draw[blue!65!black, thick, line join=round] {path_str};")

    # Extremum markers: filled blue = global max, white-filled blue = secondary strict local max, red = strict local min
    x1, y1 = tx(k1), ty(r1)
    x2, y2 = tx(k2), ty(r2)
    x3, y3 = tx(k3), ty(r3)

    if global_is_left:
        lines.append(f"  \\fill[blue!70!black] ({x1:.3f},{y1:.3f}) circle (1.7pt);")
        lines.append(f"  \\fill[white] ({x3:.3f},{y3:.3f}) circle (1.7pt);")
        lines.append(f"  \\draw[blue!70!black, thick] ({x3:.3f},{y3:.3f}) circle (1.7pt);")
    else:
        lines.append(f"  \\fill[white] ({x1:.3f},{y1:.3f}) circle (1.7pt);")
        lines.append(f"  \\draw[blue!70!black, thick] ({x1:.3f},{y1:.3f}) circle (1.7pt);")
        lines.append(f"  \\fill[blue!70!black] ({x3:.3f},{y3:.3f}) circle (1.7pt);")
    lines.append(f"  \\fill[red!75!black] ({x2:.3f},{y2:.3f}) circle (1.7pt);")

    # Clean non-overlapping annotations
    if global_is_left:
        lines.append(f"  \\node[blue!70!black, above, inner sep=2pt] at ({x1:.3f},{y1:.3f}) {{\\tiny $k_1={k1}$}};")
        lines.append(f"  \\node[red!75!black, below left, inner sep=1.5pt] at ({x2:.3f},{y2:.3f}) {{\\tiny $k_2={k2}$}};")
        lines.append(f"  \\node[blue!70!black, above, inner sep=2pt, xshift=3pt] at ({x3:.3f},{y3:.3f}) {{\\tiny $k_3={k3}$}};")
    else:
        lines.append(f"  \\node[blue!70!black, above, inner sep=2pt, xshift=2pt] at ({x1:.3f},{y1:.3f}) {{\\tiny $k_1={k1}$}};")
        lines.append(f"  \\node[red!75!black, below, inner sep=2.2pt] at ({x2:.3f},{y2:.3f}) {{\\tiny $k_2={k2}$}};")
        lines.append(f"  \\node[blue!70!black, above, inner sep=2pt] at ({x3:.3f},{y3:.3f}) {{\\tiny $k_3={k3}$}};")

    # Axis labels and panel header
    lines.append(f"  \\node[below] at ({width_cm/2:.2f},-0.42) {{$k$}};")
    lines.append(f"  \\node[above, align=center] at ({width_cm/2:.2f},{height_cm + 0.08:.2f}) {{{title}\\\\[-1pt]{{\\tiny {subtitle}}}}};")
    lines.append(r"\end{tikzpicture}")
    return "\n".join(lines)


def main():
    print("Computing exact spectra for all 3 witnesses...")
    dt1 = va.poly_G_clq(1, 23, 4, (3, 4))
    dt2a = va.poly_G_ST_Kbip(14, 5, 4, 4, 14, 5, 5, 4, 3, 2)
    dt2b = va.poly_G_bip(26, 5, 4, 2)

    p1 = make_panel_tikz(
        title=r"(a) $G_{\mathrm{clq}}^*$ ($n=5{,}068$)",
        subtitle=r"$\Delta=397$, global max at $k_1$",
        coeffs=dt1,
        k1=2685, k2=2720, k3=2731,
        k_lo=2660, k_hi=2755,
        y_lo=0.98, y_hi=1.07,
        yticks=[0.98, 1.00, 1.02, 1.04, 1.06],
        xticks=[2670, 2700, 2730],
        global_is_left=True,
    )
    p2 = make_panel_tikz(
        title=r"(b) $G_{\mathrm{ST}}^*$ ($n=6{,}852$, bip.)",
        subtitle=r"$\Delta=177$, global max at $k_1$",
        coeffs=dt2a,
        k1=4123, k2=4159, k3=4176,
        k_lo=4095, k_hi=4205,
        y_lo=0.98, y_hi=1.07,
        yticks=[0.98, 1.00, 1.02, 1.04, 1.06],
        xticks=[4110, 4150, 4190],
        global_is_left=True,
    )
    p3 = make_panel_tikz(
        title=r"(c) $G_{\mathrm{bip}}^*$ ($n=7{,}605$, bip.)",
        subtitle=r"$\Delta=25$, global max at $k_3$",
        coeffs=dt2b,
        k1=4633, k2=4649, k3=4690,
        k_lo=4605, k_hi=4720,
        y_lo=0.98, y_hi=1.09,
        yticks=[0.98, 1.00, 1.02, 1.04, 1.06, 1.08],
        xticks=[4620, 4660, 4700],
        global_is_left=False,
    )

    out_dir = HERE.parent / "paper" if (HERE.parent / "paper").is_dir() else HERE
    out_path = out_dir / "fig_profiles.tex"
    content = (
        "% Auto-generated by paper/generate_figures.py from exact integer coefficients\n"
        "\\begin{figure}[t]\n"
        "\\centering\n"
        "\\begin{tabular}{@{}c@{\\hspace{4pt}}c@{\\hspace{4pt}}c@{}}\n"
        f"{p1}\n&\n{p2}\n&\n{p3}\n"
        "\\end{tabular}\n"
        "\\caption{Normalized exact coefficient profiles $d_t(G, k)/d_t(G, k_2)$ around the non-unimodal "
        "valley $k_2$ for our three explicit counterexamples: (a)~$G_{\\mathrm{clq}}^*$ (Theorem~\\ref{thm:clq}), "
        "(b)~$G_{\\mathrm{ST}}^*$ (Theorem~\\ref{thm:bip}(a)), and (c)~$G_{\\mathrm{bip}}^*$ (Theorem~\\ref{thm:bip}(b)). "
        "Filled blue circles mark the unique \\emph{global} maximum, open blue circles mark the secondary "
        "strict \\emph{local} maximum, and red circles mark the unique strict local minimum ($y = 1$, dashed).}\n"
        "\\label{fig:profiles}\n"
        "\\end{figure}\n"
    )
    out_path.write_text(content, encoding="ascii")
    print(f"Wrote {out_path} ({len(content)} bytes, pure ASCII)")


if __name__ == "__main__":
    main()
