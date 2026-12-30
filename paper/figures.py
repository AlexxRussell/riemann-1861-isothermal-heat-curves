"""Rebuild the two mathematical vector figures with embedded fonts and clean PDF metadata."""
from math import exp, sqrt
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import FancyArrowPatch

matplotlib.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "sans-serif",
    "font.sans-serif": ["DejaVu Sans"],
    "mathtext.fontset": "dejavuserif",
    "axes.unicode_minus": True,
})

BASE = Path(__file__).resolve().parent
INK = "#183854"
MUTED = "#49687A"
GRID = "#DAE5E8"
AXIS = "#8FAAB3"
COLORS = ["#AF5325", "#154B78", "#007E73"]
W_PT, H_PT = 452.0, 194.0
FIGSIZE = (W_PT / 72.0, H_PT / 72.0)


def grid_values(a: float, b: float, n: int) -> list[float]:
    return [a + (b - a) * i / n for i in range(n + 1)]


def _setup_canvas(left_title: str, right_title: str, labels: list[str]):
    fig = plt.figure(figsize=FIGSIZE, dpi=300)
    # Panel headers A and B
    for x_fig, letter, title in [(3 / W_PT, "A", left_title), (234 / W_PT, "B", right_title)]:
        fig.text(x_fig, 181 / H_PT, letter, fontsize=9, fontweight="bold",
                 color=COLORS[2], ha="left", va="bottom")
        fig.text(x_fig + 15 / W_PT, 181 / H_PT, title, fontsize=9, fontweight="bold",
                 color=INK, ha="left", va="bottom")
        line = Line2D([x_fig, x_fig + 213 / W_PT], [174 / H_PT, 174 / H_PT],
                      transform=fig.transFigure, color=AXIS, linewidth=0.55)
        fig.add_artist(line)

    # Bottom shared legend
    for x_pt, col, lab in zip([100, 195, 290], COLORS, labels, strict=True):
        x0 = x_pt / W_PT
        x1 = (x_pt + 20) / W_PT
        ym = 7.8 / H_PT
        fig.add_artist(Line2D([x0, x1], [ym, ym], transform=fig.transFigure,
                              color=col, linewidth=1.6, solid_capstyle="round"))
        fig.add_artist(Line2D([(x0 + x1) / 2], [ym], transform=fig.transFigure,
                              marker="o", markersize=4.6, markerfacecolor=col,
                              markeredgecolor="white", markeredgewidth=0.75, linestyle="None"))
        fig.text((x_pt + 27) / W_PT, 5.1 / H_PT, f"s = {lab}",
                 fontsize=7.5, color=INK, ha="left", va="bottom")
    return fig


def _style_axes(ax, domain, xt, yt, xlab, ylab):
    xm, ym, xM, yM = domain
    ax.set_xlim(xm, xM)
    ax.set_ylim(ym, yM)
    ax.set_xticks(xt)
    ax.set_yticks(yt)
    ax.set_xticklabels([f"{x:g}".replace("-", "\u2212") for x in xt], fontsize=6.7, color=MUTED)
    ax.set_yticklabels([f"{y:g}".replace("-", "\u2212") for y in yt], fontsize=6.7, color=MUTED)
    ax.tick_params(length=0, pad=3.5)
    ax.grid(True, color=GRID, linewidth=0.5, zorder=0)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.spines["left"].set_color(AXIS)
    ax.spines["bottom"].set_color(AXIS)
    ax.spines["left"].set_linewidth(0.7)
    ax.spines["bottom"].set_linewidth(0.7)
    ax.set_facecolor("none")
    pos = ax.get_position()
    if xlab:
        ax.figure.text(pos.x1 + 5 / W_PT, pos.y0 - 2.5 / H_PT, xlab,
                       fontsize=10, color=INK, ha="left", va="bottom")
    if ylab:
        ax.figure.text(pos.x0 - 15 / W_PT, pos.y1 + 0.5 / H_PT, ylab,
                       fontsize=10, color=INK, ha="right", va="bottom")


def unit_slice(r: float, s: float) -> tuple[float, float]:
    u = (1 - r - r**3 / 3 - s * r) / (1 + r * r)
    return -1 + r - r**3 / 3 - s * r + u * (1 - r * r), -1 + r * r + s + 2 * r * u


def scale(r: float, s: float) -> float:
    return 1 + 2 * (1 - r - r**3 / 3) ** 2 / s**2


def fibres() -> None:
    fig = _setup_canvas(
        "Isothermal curves in the xz-plane",
        "Gradient scale along a curve",
        ["0.85", "1.00", "1.15"],
    )
    ax1 = fig.add_axes([37 / W_PT, 37 / H_PT, (199 - 37) / W_PT, (164 - 37) / H_PT])
    ax2 = fig.add_axes([260 / W_PT, 37 / H_PT, (427 - 260) / W_PT, (164 - 37) / H_PT])

    _style_axes(ax1, (-0.58, -0.5, 0.58, 0.41),
                [-0.4, -0.2, 0, 0.2, 0.4], [-0.4, -0.2, 0, 0.2, 0.4], r"$x$", r"$z$")
    _style_axes(ax2, (-0.14, 1.9, 0.14, 4.8),
                [-0.12, -0.06, 0, 0.06, 0.12], [2, 2.5, 3, 3.5, 4, 4.5], r"$\tau$", r"$\Lambda$")

    for r in [-0.135, -0.09, -0.045, 0, 0.045, 0.09, 0.135]:
        pts = [unit_slice(r, s) for s in [0.85, 1.15]]
        ax1.plot([p[0] for p in pts], [p[1] for p in pts],
                 color=AXIS, linewidth=0.6, linestyle=(0, (2.2, 2.4)), zorder=1)

    ps = grid_values(-0.135, 0.135, 191)
    for s, col in zip([0.85, 1.0, 1.15], COLORS, strict=True):
        pts = [unit_slice(r, s) for r in ps]
        ax1.plot([p[0] for p in pts], [p[1] for p in pts],
                 color=col, linewidth=1.7, solid_capstyle="round", zorder=2)
        ax2.plot(ps, [scale(r, s) for r in ps],
                 color=col, linewidth=1.7, solid_capstyle="round", zorder=2)
        p0 = unit_slice(0.0, s)
        ax1.plot([p0[0]], [p0[1]], marker="o", markersize=5.2,
                 markerfacecolor=col, markeredgecolor="white", markeredgewidth=0.8, zorder=3)
        ax2.plot([0.0], [scale(0.0, s)], marker="o", markersize=5.2,
                 markerfacecolor=col, markeredgecolor="white", markeredgewidth=0.8, zorder=3)

    fig.savefig(
        BASE / "fibres.pdf",
        metadata={
            "Title": "Three fibres and the scale along each",
            "Author": "Alexander J. D. Russell",
            "Subject": "Companion figure for Riemann's 1861 isothermal curve systems manuscript",
            "Creator": "Mathematical figures",
        },
    )
    plt.close(fig)


def curve(r: float, s: float) -> tuple[float, float, float]:
    return r * r - r, r * sqrt(1 - (r - 1) ** 2), s - r


def temp(t: float, s: float) -> float:
    return exp(-s * s / (8 * t)) / sqrt(t)


def cone() -> None:
    fig = _setup_canvas(
        "Isothermal curves on H = 1",
        "Temperature over time",
        ["0.75", "1.00", "1.25"],
    )
    # Left panel: exact affine projection onto [0, 225] x [18, 172] pt
    ax1 = fig.add_axes([0.0, 0.0, 1.0, 1.0], zorder=0)
    ax1.set_xlim(0, W_PT)
    ax1.set_ylim(0, H_PT)
    ax1.axis("off")

    def view(x: float, y: float, z: float) -> tuple[float, float]:
        return 96 + 96 * x + 64 * (y - 1), 99 - 26 * x + 31 * (y - 1) + 90 * z

    rs = grid_values(0.50, 1.48, 160)
    for s in [0.70, 0.80, 0.90, 1.00, 1.10, 1.20, 1.30]:
        pts = [view(*curve(r, s)) for r in rs]
        ax1.plot([p[0] for p in pts], [p[1] for p in pts], color=GRID, linewidth=0.5, zorder=1)
    for r in grid_values(0.50, 1.48, 13):
        pts = [view(*curve(r, s)) for s in [0.70, 1.30]]
        ax1.plot([p[0] for p in pts], [p[1] for p in pts], color=GRID, linewidth=0.5, zorder=1)

    x0, y0 = 24.0, 53.0
    for dx, dy, name in [(18.0, -4.875, r"$x$"), (12.0, 5.81, r"$y$"), (0.0, 17.0, r"$z$")]:
        ax1.plot([x0, x0 + dx], [y0, y0 + dy], color=MUTED, linewidth=0.75, zorder=2)
        ax1.text(x0 + dx + (1.5 if dx else -3.0), y0 + dy + (2.0 if dy > 0 else -7.5),
                 name, fontsize=9, color=MUTED, ha="left", va="bottom")

    ax2 = fig.add_axes([260 / W_PT, 37 / H_PT, (427 - 260) / W_PT, (164 - 37) / H_PT], zorder=2)
    _style_axes(ax2, (0.0, 0.0, 0.85, 1.75),
                [0, 0.2, 0.4, 0.6, 0.8], [0, 0.4, 0.8, 1.2, 1.6], r"$t$", r"$u$")

    ts = grid_values(0.002, 0.85, 301)
    for s, col in zip([0.75, 1.0, 1.25], COLORS, strict=True):
        pts = [view(*curve(r, s)) for r in rs]
        ax1.plot([p[0] for p in pts], [p[1] for p in pts],
                 color=col, linewidth=1.8, solid_capstyle="round", zorder=3)
        p1 = view(*curve(1.0, s))
        ax1.plot([p1[0]], [p1[1]], marker="o", markersize=5.2,
                 markerfacecolor=col, markeredgecolor="white", markeredgewidth=0.8, zorder=4)
        ax2.plot(ts, [temp(t, s) for t in ts],
                 color=col, linewidth=1.8, solid_capstyle="round", zorder=3)
        tmax = s * s / 4.0
        ax2.plot([tmax], [temp(tmax, s)], marker="o", markersize=5.2,
                 markerfacecolor=col, markeredgecolor="white", markeredgewidth=0.8, zorder=4)

    fig.savefig(
        BASE / "cone.pdf",
        metadata={
            "Title": "Three curves on the surface H = 1 and their temperatures",
            "Author": "Alexander J. D. Russell",
            "Subject": "Companion figure for Riemann's 1861 isothermal curve systems manuscript",
            "Creator": "Mathematical figures",
        },
    )
    plt.close(fig)


if __name__ == "__main__":
    fibres()
    cone()
