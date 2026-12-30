# Changelog

## 0.1.0 - 2026-12-29

- Initial standalone zero-import Lean 4 (`v4.37.1`) release of `NavierStokes3DCore.lean` (`832L`, `40,807B`, SHA-256 `77dabea4189a66e0bffb147f62ecc924eec4384cef9237647db7271a2f9914f3`).
- Includes faithful `HasDeriv` relation (`const`, `id`, `neg`, `add`, `mul`, `inv`, `exp_comp`) inside `RealCalcModel.noninc_of_deriv_nonpos`, explicit `HasDeriv` witness derivations in all three ODE/Gronwall theorems, and `ns3d_enstrophy_dissipation_ineq`.
- `6/13` headline theorems depend on zero axioms; `4/13` depend only on `[propext]`; `3/13` depend strictly on `[propext, Classical.choice, Quot.sound]`.
- Verified with `lean -DautoImplicit=false` (`0` errors, `0` warnings).
