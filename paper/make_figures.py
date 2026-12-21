"""Regenerate all 6 publication-grade figures in paper/figures/ from verified CSV datasets."""

from __future__ import annotations

import csv
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
OUT = Path(__file__).resolve().parent / "figures"
OUT.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
    "lines.linewidth": 1.8,
    "figure.dpi": 220,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.08,
})

C_CIRCLE = 2.004156561207559


def read_csv_rows(rel_path: str) -> list[dict[str, str]]:
    with (ROOT / rel_path).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def circulant_decay_rates(n: int) -> np.ndarray:
    """Exact normalized decay rates s_k > 0 (k=1..n-1) for the circulant chain on Z/nZ."""
    k = np.arange(1, n)
    m = np.minimum(k, n - k)
    lam = np.exp(-C_CIRCLE * (np.log(m + 1.0) ** 2))
    lam = lam / lam.sum()
    return -np.log(lam)


def make_fig1() -> None:
    rows = read_csv_rows("Task-1/results/task2_Gt.csv")
    t = np.array([float(r["t"]) for r in rows])
    g_inf = np.array([float(r["envelope_G_inf"]) for r in rows])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))

    ns_left = [64, 256, 1024, 4096]
    colors = ["#1f77b4", "#ff7f0e", "#2ca02c", "#d62728"]
    for n, col in zip(ns_left, colors):
        gn = np.array([float(r[f"n={n}"]) for r in rows])
        ax1.loglog(t, gn, color=col, label=f"$n={n}$")
    ax1.loglog(t, g_inf, color="black", linestyle="--", linewidth=2.0, label=r"Envelope $G_\infty(t)$")
    ax1.set_xlim(1e-2, 5.0)
    ax1.set_ylim(0.95, 1e7)
    ax1.set_xlabel(r"Time $t$")
    ax1.set_ylabel(r"Return trace $G_n(t)$")
    ax1.set_title(r"Uniformly bounded trace $G_n(t) \leq G_\infty(t)$")
    ax1.legend(loc="upper right", frameon=True)

    eps = np.logspace(-6, 0, 300)
    for n, col in zip(ns_left, colors):
        s = circulant_decay_rates(n)
        # Exact integral: int_eps^inf (G_n(2t) - 1) e^{-t} dt = sum_{k=1}^{n-1} e^{-(1+2s_k)eps} / (1+2s_k)
        denom = 1.0 + 2.0 * s
        vals = np.exp(-np.outer(eps, denom)) @ (1.0 / denom)
        half_ed2 = float(np.sum(1.0 / denom))
        ax2.semilogx(eps, vals, color=col, label=rf"$n={n}$ ($\frac{{1}}{{2}}\mathbb{{E}}[d_n^2]={half_ed2:.2f}$)")
    ax2.invert_xaxis()
    ax2.set_xlabel(r"Lower cutoff $\varepsilon$ (decreasing $\to 0$)")
    ax2.set_ylabel(r"$\int_\varepsilon^\infty (G_n(2t)-1)\,e^{-t}\,dt$")
    ax2.set_title(r"Small-$t$ divergence of Aldous's integral")
    ax2.legend(loc="upper left", frameon=True)

    fig.tight_layout()
    fig.savefig(OUT / "fig1_lower_cutoff.png")
    plt.close(fig)


def make_fig2() -> None:
    rows = read_csv_rows("Task-1/results/task3_counterexample.csv")
    weights_meta = [
        ("e^{-t}", r"$w(t)=e^{-t}$", "#1f77b4", "o"),
        ("e^{-t}/(1+t)^2", r"$w(t)=e^{-t}/(1+t)^2$", "#2ca02c", "s"),
        ("e^{-t-1/t}", r"$w(t)=e^{-t-1/t}$", "#d62728", "^"),
    ]

    fig, ax = plt.subplots(figsize=(6.4, 4.1))
    for key, label, col, mk in weights_meta:
        sub = [r for r in rows if r["weight"] == key]
        N = np.array([float(r["N"]) for r in sub])
        obs = np.array([float(r["sum_c_partial"]) for r in sub])
        pred = np.array([float(r["predicted"]) for r in sub])
        a_star = float(sub[0]["A_star"])
        ax.semilogx(N, obs, marker=mk, markersize=6, color=col, label=rf"{label} ($A^*={a_star:.3f}$)")
        ax.semilogx(N, pred, linestyle="--", linewidth=1.3, color=col, alpha=0.8)

    ax.plot([], [], color="gray", linestyle="--", linewidth=1.3, label=r"Exact harmonic theory $e^{-A^*}H_N$")
    ax.set_xlabel(r"Truncation index $N$")
    ax.set_ylabel(r"Partial sum $\sum_{i=1}^{N} c_i$")
    ax.set_title(r"Theorem 3.8 counterexample chains defeating fixed weights $w(t)$")
    ax.legend(loc="upper left", frameon=True)

    fig.tight_layout()
    fig.savefig(OUT / "fig2_weight_impossibility.png")
    plt.close(fig)


def make_fig3() -> None:
    rows = read_csv_rows("Task-1/results/task3_repair.csv")
    ns = np.array([float(r["n"]) for r in rows])
    sum_c = np.array([float(r["sum_c_i>=1"]) for r in rows])

    fig, ax = plt.subplots(figsize=(6.2, 3.9))
    ax.semilogx(ns, sum_c, marker="o", markersize=6.5, color="#1f77b4",
                label=r"$\sum_{i\in I} c_i$ under $w^*(t)=e^{-t}\min(1,G(2t)^{-2})$")
    ax.axhline(0.25, color="#d62728", linestyle="--", linewidth=1.8,
               label=r"Sharp universal upper bound $1/4$ (Theorem 3.9)")
    ax.set_ylim(0.0, 0.30)
    ax.set_xlabel(r"Circulant chain size $n$")
    ax.set_ylabel(r"Total spectral weight $\sum_{i\in I} c_i$")
    ax.set_title(r"Universal chain-dependent repair $w^*(t)$ on circulant chains")
    ax.legend(loc="lower right", frameon=True)

    fig.tight_layout()
    fig.savefig(OUT / "fig3_weight_repair.png")
    plt.close(fig)


def make_fig4() -> None:
    rows = read_csv_rows("Task-2/results/task2_branch_limit.csv")
    fig, ax = plt.subplots(figsize=(6.4, 4.1))

    ts = [("0.02", "#1f77b4", "o"), ("0.2", "#ff7f0e", "s"), ("2.0", "#2ca02c", "^")]
    for t_str, col, mk in ts:
        sub = [r for r in rows if r["N"] == "128" and r["t"] == t_str]
        ns = np.array([int(r["leaf_index_n"]) for r in sub])
        d1 = np.array([float(r["L1_pi_distance_to_hub_average"]) for r in sub])
        ax.semilogy(ns, d1, marker=mk, markersize=5, color=col, label=rf"$t={t_str}$")

    ax.set_xlabel(r"Leaf index $n$")
    ax.set_ylabel(r"$\|\hat{p}_t(\ell_n,\cdot) - \frac{1}{2}(\hat{p}_t(a,\cdot)+\hat{p}_t(b,\cdot))\|_{L^1(\pi)}$")
    ax.set_title(r"Branch-point convergence to $z = \frac{1}{2}(\Phi_w(a)+\Phi_w(b)) \in K^{(w)}\setminus\Phi_w(\Omega_0)$")
    ax.legend(loc="upper right", frameon=True)

    fig.tight_layout()
    fig.savefig(OUT / "fig4_branch_point.png")
    plt.close(fig)


def make_fig5() -> None:
    rows = read_csv_rows("Task-3/results/t3_uniform_diagonal.csv")
    fig, ax = plt.subplots(figsize=(6.5, 4.1))

    specs = [
        ("star", "0.05", "#1f77b4", "-", "o", r"star, $t=0.05$"),
        ("star", "0.5", "#2ca02c", "-", "s", r"star, $t=0.5$"),
        ("star", "2.0", "#9467bd", "-", "^", r"star, $t=2.0$"),
        ("sqrtstar", "0.05", "#d62728", "--", "o", r"sqrtstar, $t=0.05$"),
        ("sqrtstar", "0.5", "#ff7f0e", "--", "s", r"sqrtstar, $t=0.5$"),
        ("sqrtstar", "2.0", "#8c564b", "--", "^", r"sqrtstar, $t=2.0$"),
    ]
    for fam, t_str, col, ls, mk, lab in specs:
        sub = [r for r in rows if r["family"] == fam and r["t"] == t_str]
        ns = np.array([int(r["N"]) for r in sub])
        dt = np.array([float(r["partial_D"]) for r in sub])
        ax.semilogy(ns, dt, color=col, linestyle=ls, marker=mk, markersize=5, label=lab)

    ax.set_xlabel(r"Truncation size $N$ (number of leaves)")
    ax.set_ylabel(r"$D(t) = \sum_{i\in I} \lambda_i^{2t}\|\nu_i\|_{L^\infty(\pi)}^2$")
    ax.set_title(r"Regularity hierarchy: $(UD) \subset \mathrm{Def.\,2.6}$ (strict; star vs. sqrtstar)")
    ax.legend(loc="center left", ncol=2, frameon=True)

    fig.tight_layout()
    fig.savefig(OUT / "fig5_regularity_hierarchy.png")
    plt.close(fig)


def make_fig6() -> None:
    rows = read_csv_rows("Task-3/results/t3_metric.csv")
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))

    truncs = [
        ("16", "#2ca02c", "s", 6.5, 0.85, "none"),
        ("24", "#ff7f0e", "^", 6.0, 0.90, "none"),
        ("32", "#1f77b4", "o", 4.2, 1.00, "#1f77b4"),
    ]
    for n_str, col, mk, ms, alpha, mfc in truncs:
        sub = [r for r in rows if r["family"] == "star" and r["N"] == n_str]
        ns = np.array([int(r["n"]) for r in sub])
        dw = np.array([float(r["dw_ln_a"]) for r in sub])
        dpsi = np.array([float(r["dpsi_ln_a"]) for r in sub])
        ax1.semilogy(ns, dw, color=col, marker=mk, markersize=ms, markerfacecolor=mfc,
                     alpha=alpha, label=rf"$N={n_str}$")
        ax2.plot(ns, dpsi, color=col, marker=mk, markersize=ms, markerfacecolor=mfc,
                 alpha=alpha, label=rf"$N={n_str}$")

    ax1.set_xlabel(r"Leaf index $n$")
    ax1.set_ylabel(r"$d_{w^*}(\ell_n, a)$")
    ax1.set_title(r"Unbounded Aldous metric $d_{w^*}$ ($\mathrm{diam}=\infty$)")
    ax1.legend(loc="upper left", frameon=True)

    ax2.axhline(0.1195984, color="black", linestyle="--", linewidth=1.3,
                label=r"$d_\psi(z, a) \approx 0.1196$")
    ax2.set_xlabel(r"Leaf index $n$")
    ax2.set_ylabel(r"$d_\psi(\ell_n, a)$")
    ax2.set_title(r"Bounded rescaled metric $d_\psi$ ($\psi_i = \arctan\nu_i$)")
    ax2.legend(loc="upper right", frameon=True)

    fig.tight_layout()
    fig.savefig(OUT / "fig6_metric_diameter.png")
    plt.close(fig)


def main() -> None:
    make_fig1()
    make_fig2()
    make_fig3()
    make_fig4()
    make_fig5()
    make_fig6()
    for p in sorted(OUT.glob("fig*.png")):
        print(f"Wrote {p.name} ({p.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
