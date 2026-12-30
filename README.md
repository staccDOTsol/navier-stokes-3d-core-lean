> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# navier-stokes-3d-core-lean

Standalone, zero-import Lean 4 (`v4.37.1`) formalization of the core algebraic, scaling, vortex-stretching, enstrophy-dissipation, small-data global regularity, finite-time blowup lower bound, and BKM/Prodi-Serrin Gronwall barriers for the 3D incompressible Navier-Stokes equations:

$$\partial_t u + (u \cdot \nabla) u + \nabla p = \nu \Delta u, \qquad \nabla \cdot u = 0.$$

## Headline Theorems (`namespace NavierStokes3DCore`)

| Theorem | Axioms | Statement |
|---|---|---|
| `energy_scaling_dichotomy` | **0 axioms** | Exact energy scaling exponent `2 - d`: `+1` (1D subcritical), `0` (2D critical), `-1` (3D supercritical) |
| `enstrophy_scaling_3d` | **0 axioms** | Exact 3D enstrophy scaling exponent `4 - d = 1` |
| `lps_3d_classic_pairs` | **0 axioms** | Prodi-Serrin-Ladyzhenskaya criticality `2p + 3q = pq` verified for `(4,8), (5,5), (6,4), (9,3)` |
| `vortex_stretching_3d_positive_witness` | **0 axioms** | Explicit divergence-free 3D gradient (`tr A = 0`) with strictly positive vortex stretching `omega . (A * omega) = 2 > 0` |
| **`ns3d_small_data_persists`** | **0 axioms** | With `HasDeriv` witnesses and `E' <= 0`, `Y' <= 0` on `[0, T]`, `E(T) * Y(T) <= E(0) * Y(0)` |
| **`ns3d_gronwall_bkm_lps`** | **0 axioms** | With `HasDeriv Y Y'`, `HasDeriv G g`, `G(0) = 0`, `Y' <= g * Y`: `Y(T) <= Y(0) * exp(G(T))` (covers BKM and LPS) |
| `vortex_stretching_2d_zero` | `[propext]` | Exact 2D vanishing: `omega = (0,0,w3), d_3 u = 0 => (omega . grad) u = 0` |
| **`ns3d_small_data_global_barrier`** | `[propext]` | Leray/Ladyzhenskaya/Fujita-Kato barrier: `C4 * E * Y <= nu^4` with `Y^2 <= E * Z` and `S^4 <= C4 * Y^3 * Z^3` forces `S <= nu * Z` |
| **`ns3d_enstrophy_dissipation_ineq`** | `[propext]` | Pure polynomial 3D enstrophy-dissipation bound via double AM-GM: `4 * S * nu^3 <= 3 * nu^4 * Z + C4 * Y^3` |
| **`ns3d_blowup_time_lower_bound`** | `[propext]` | With `HasDeriv Y Y'` and `Y' <= c * Y^3`, `Y(T)^2 * (1 - 2 c Y(0)^2 T) <= Y(0)^2` (no blowup before `T* = 1/(2cY(0)^2)`) |
| `ns_scaling_exponents_unique` | std-3 | Invariance of `d_t u + (u . grad) u = nu * Delta u` forces `alpha = 1, beta = 2` |
| `lps_3d_range` | std-3 | Any finite 3D LPS critical pair `(p, q)` satisfies `3 < p` and `2 < q` |
| `young_34_14_int` | std-3 | Exact SOS Young's inequality `4 u^3 v <= 3 u^4 + v^4` for all `u, v >= 0` |

Standard Lean axioms: `[propext, Classical.choice, Quot.sound]`.

## Honest Scope & Precision Notes

- `RealCalcModel` is an explicit structure parameter (NOT a Lean `axiom`) containing a faithful `HasDeriv : (α -> α) -> (α -> α) -> α -> Prop` relation with all 7 standard calculus rules (`const`, `id`, `neg`, `add`, `mul`, `inv` with `f t != 0`, `exp_comp`), required inside `noninc_of_deriv_nonpos`. It is classically inhabited by `(R, +, *, -, ^-1, <=, exp, HasDerivAt)` via the Mean Value Theorem.
- Minor docstring note: header line 27 says `E * Y < nu^4 / (2 * C4)`, while the actual theorem `ns3d_small_data_global_barrier` proves the sharper `C4 * (E * Y) <= nu^4`.
- This module does **not** claim to solve the open Clay Millennium global regularity problem for arbitrary large smooth 3D initial data.

## Verification

```sh
lean -DautoImplicit=false NavierStokes3DCore.lean
sha256sum -c SHA256SUMS.txt
```

Zero Mathlib, zero `Std`, `0` imports, `0` `set_option`, zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero `axiom`.

Author: Jarett Dunn (`@staccoverflow`). License: MIT.
