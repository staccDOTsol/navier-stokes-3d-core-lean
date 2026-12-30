> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# navier-stokes-3d-core-lean

Standalone, zero-import Lean 4 (`v4.37.1`) formalization of the core algebraic, scaling, vortex-stretching, enstrophy-dissipation, small-data global regularity, finite-time blowup lower bound, and BKM/Prodi-Serrin Gronwall barriers for the 3D incompressible Navier-Stokes equations:

$$\partial_t u + (u \cdot \nabla) u + \nabla p = \nu \Delta u, \qquad \nabla \cdot u = 0.$$

## 17 public theorems (`namespace NavierStokes3DCore`)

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
| `ns3d_vortex_stretching_tilting_sharp` | std-3 | Sharp joint bound on stretching and tilting for the gradient’s own curl, with a nonnegative correction and both equality criteria |
| `ns3d_strain_vorticity_eigenframe_sharp` | std-3 | Sharp volume bound for vorticity and its first two strain images, with an optimal correction and both equality criteria |
| `ns3d_cubic_strain_stretching_sharp` | std-3 | Sharp two-sided bound on the cubic strain invariant at fixed energy, curl, stretching and tilting, with the exact gap and equality criterion |
| `ns3d_lamb_helicity_sharp` | std-3 | Sharp joint bound for Lamb-vector strain and corrected convective acceleration at fixed gradient, speed and helicity, with an exact square remainder |

Standard Lean axioms: `[propext, Classical.choice, Quot.sound]`.

## Sharp pointwise vortex estimate

Let $A_{ij}=\partial_j u_i$ be trace-free. Write $w=(A_{32}-A_{23}, A_{13}-A_{31}, A_{21}-A_{12})$, $W=|w|^2$, $G=\|A\|_F^2$, and $P=w\cdot Aw$. The theorem proves both the following inequality and the bound with the last term omitted.

$$81P^2 + 108 |w\times Aw|^2 + (3W-4G)^2(3W+2G) \le 32G^3.$$

Equality in the displayed bound holds exactly when $2W(z\cdot Az)+P|z|^2=0$ for every $z\perp w$. For nonzero curl this means the strain quadratic form is isotropic on the transverse plane. Equality with the last term omitted additionally requires $3W=4G$. Three checked integer matrices witness sharpness.

The proof works over a linearly ordered commutative ring using Lean’s built-in classes. `Vec3` and `Mat3` take a scalar type and default to `Int` in type annotations. The result is pointwise and uses no `RealCalcModel` hypotheses.

## Strain eigenframe and vorticity

For the same gradient and curl, take $B=A+A^\mathsf{T}$, $v=Bw$, $K=(w\times v)\cdot Bv$, $c=2G-W$ and $d=\det B$. The strain discriminant is $\Delta=4c^3-27d^2$. With $T=w\cdot v$, $H=2cW-3|v|^2$ and $F=3c^2T^2+9dTH+cH^2$, the eigenframe theorem proves $F\ge0$ and

$$27K^2 \le 27K^2 + WF \le \Delta W^3.$$

The first and last expressions agree exactly when $\Delta=0$ or $T=H=0$. The corrected bound also admits equality when $w\times v=0$. For distinct real strain eigenvalues, $T=H=0$ means equal squared vorticity components along the three principal axes. The proof uses no spectral hypothesis. See the [proof and verification report](NEXT_STEP_RESULT_V2.md) for the exact gap and sharpness witnesses.

## Cubic strain at fixed stretching and tilting

How much can $\operatorname{tr}(S^3)$ vary if $G,W,P$ and $L=|w\times Aw|^2$ are fixed? Write $C=\operatorname{tr}(B^3)=8\operatorname{tr}(S^3)$, where $S=B/2$. Set $D=cW^2-3P^2-4L$ and $M=CW^3+6P(cW^2-4P^2-6L)$. Lean proves $D\ge0$ and

$$M^2\le144L^2D,\qquad 144L^2D-M^2=9W^3K^2.$$

Equality holds exactly when $K=0$. For $W>0$ over the reals, the interval is exact. A private Lean proof constructs a gradient for every allowed $C$ over ordered fields with square roots of nonnegative elements. For example, at $(G,W,P,L)=(24,4,8,64)$ the range of $\operatorname{tr}(S^3)$ is $[-30,18]$. See the [V3 proof, sharpness construction and verification](NEXT_STEP_RESULT_V3.md).

## Lamb vector at fixed speed and helicity

Fix the entire gradient $A$. For velocity $u$, let $H=w\cdot u$ be helicity density and $x=w\times u$ the Lamb vector. Its squared length is $X=W|u|^2-H^2$. Using $B,P,D$ above, define

$$
J=W x\cdot Bx+PX,\qquad F=2W x\cdot Au-WX-2H x\cdot Aw.
$$

The pair satisfies $J^2+WF^2=X^2D$. For arbitrary weights $a,b$, Lean proves

$$(aJ+bWF)^2\le (a^2+Wb^2)X^2D.$$

The exact gap is $W(aF-bJ)^2$, and equality holds precisely when $aF=bJ$. With nonzero curl over the reals, every point on the ellipse and every value in each projected interval is attained at the prescribed speed and helicity. The [V4 report](NEXT_STEP_RESULT_V4.md) gives both constructions and four exact velocities for the same gradient.

## Honest Scope & Precision Notes

- `RealCalcModel` is an explicit structure parameter (NOT a Lean `axiom`) containing a faithful `HasDeriv : (α -> α) -> (α -> α) -> α -> Prop` relation with all 7 standard calculus rules (`const`, `id`, `neg`, `add`, `mul`, `inv` with `f t != 0`, `exp_comp`), required inside `noninc_of_deriv_nonpos`. It is classically inhabited by `(R, +, *, -, ^-1, <=, exp, HasDerivAt)` via the Mean Value Theorem.
- The header describes `E * Y <= nu^4 / (2 * C4)`. The formal hypothesis of `ns3d_small_data_global_barrier` is `C4 * (E * Y) <= nu^4`.
- This module does **not** claim to solve the open Clay Millennium global regularity problem for arbitrary large smooth 3D initial data.

## Verification

```sh
lean -DautoImplicit=false -DwarningAsError=true NavierStokes3DCore.lean
shasum -a 256 -c SHA256SUMS.txt
```

Zero Mathlib, zero `Std`, `0` imports, `0` `set_option`, zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero `axiom`.

Author: Jarett Dunn (`@staccoverflow`). License: MIT.
