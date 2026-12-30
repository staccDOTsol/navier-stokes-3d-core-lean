/-
  NavierStokes3DCore.lean
  Standalone zero-import Lean 4 (v4.37.1) formalization of the core algebraic,
  scaling, energy-enstrophy dissipation, small-data global regularity, finite-time
  blowup-time lower bound, and BKM/Prodi-Serrin Gronwall inequalities for the
  3D incompressible Navier-Stokes equations:
    d_t u + (u . grad) u + grad p = nu * Delta u,   div u = 0.

  Contents (`namespace NavierStokes3DCore`):
    1. Exact Navier-Stokes scaling invariance (`alpha = 1, beta = 2`),
       dimensionless 2D-vs-3D energy-scaling gap (`2 - d`), and the
       Prodi-Serrin-Ladyzhenskaya (LPS) criticality equation
       `2/q + 3/p = 1` (plus exact verification at all classic endpoints).
    2. Pointwise vortex geometry and the 2D limit:
       - `vortex_stretching_2d_zero`: vanishing stretching in 2D.
       - `vortex_stretching_3d_positive_witness`: trace-free A with positive stretching.
       - `ns3d_vortex_stretching_tilting_sharp`: joint sharp bound with
         a nonnegative correction and both equality criteria for the actual curl.
       - `ns3d_strain_vorticity_eigenframe_sharp`: strain discriminant bound
         for the volume of w, Bw, B²w with a sharp correction and equality cases.
       - `ns3d_cubic_strain_stretching_sharp`: sharp interval for tr(B³)
         at fixed gradient energy, squared curl, stretching and squared tilting.
       - `ns3d_lamb_helicity_sharp`: Lamb strain and shear at fixed speed and helicity.
    3. Pure polynomial Young's inequality (`4 * u^3 * v <= 3 * u^4 + v^4`)
       via exact SOS factorization `(u - v)^2 * (3*u^2 + 2*u*v + v^2) >= 0`.
    4. Minimal ordered-field + derivative + exp structure `RealCalcModel`
       (a structure parameter, NOT a Lean `axiom`), proving:
       - `ns3d_enstrophy_dissipation_ineq`: from 3D Young's inequality
         `4 * u^3 * v <= 3 * u^4 + v^4` (pure polynomial, zero fractional powers),
         proves `4 * S * nu^3 <= 3 * nu^4 * Z + C4 * Y^3`.
       - `ns3d_small_data_global_barrier`: if `E * Y <= nu^4 / (2 * C4)`
         (with Poincare/Cauchy-Schwarz `Y^2 <= E * Z`), then `S <= nu * Z`
         (viscous absorption!), giving `Y' <= 0`, `E' <= 0`, and
         `(E * Y)' <= 0` for ALL time (exact small-data global regularity barrier!).
       - `ns3d_blowup_time_lower_bound`: from `Y'(t) <= c * Y(t)^3` and
         `Y(t) > 0`, proves the exact Bernoulli bound
           `Y(t)^2 * (1 - 2 * c * Y(0)^2 * t) <= Y(0)^2`
         for all `t >= 0` with `2 * c * Y(0)^2 * t < 1` (explicit lower bound
         `T* >= 1 / (2 * c * Y(0)^2)` on any finite-time blowup).
       - `ns3d_gronwall_bkm_lps`: exact exponential regularity bound
         `Y(t) <= Y(0) * exp(G(t))` whenever `Y'(t) <= g(t) * Y(t)` and `G' = g`
         (covers both Beale-Kato-Majda `g = C * ||omega||_inf` and LPS
         `g = C * nu^(-alpha) * ||u||_{L^p}^q`).

  Honest scope note:
    This file formalizes the exact finite-dimensional algebraic, scaling,
    and ODE/Gronwall barriers inside an explicit `RealCalcModel` interface.
    It does NOT claim to solve the open Clay Millennium global regularity
    problem for arbitrary large smooth 3D initial data.

  Standalone proofs checked by the Lean kernel. Axiom dependencies are
  contained in [`propext`, `Classical.choice`, `Quot.sound`].

  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace NavierStokes3DCore

/-! ## Section 1: Exact scaling invariance, 2D-vs-3D gap, and LPS criticality -/

/-- Exact uniqueness of Navier-Stokes scaling exponents for
    `u_lambda(t, x) = lambda^alpha * u(lambda^beta * t, lambda * x)`:
    - `d_t u` scales as `alpha + beta`
    - `(u . grad) u` scales as `2 * alpha + 1`
    - `nu * Delta u` scales as `alpha + 2`
    Equating all three forces `alpha = 1` and `beta = 2`. -/
theorem ns_scaling_exponents_unique (alpha beta : Int)
    (h1 : alpha + beta = 2 * alpha + 1)
    (h2 : alpha + beta = alpha + 2) :
    alpha = 1 ∧ beta = 2 := by
  omega

/-- Exact scaling exponent of kinetic energy `E(u) = ||u||_{L^2(R^d)}^2`
    under `u_lambda(t, x) = lambda * u(lambda^2 * t, lambda * x)`:
    `E(u_lambda) = lambda^(2 - d) * E(u)`. -/
def energyScalingExp (d : Int) : Int := 2 - d

/-- Exact 1D / 2D / 3D energy-scaling dichotomy:
    - `d = 1`: subcritical (`+1 > 0`)
    - `d = 2`: critical (`0`)
    - `d = 3`: supercritical (`-1 < 0`) -/
theorem energy_scaling_dichotomy :
    energyScalingExp 1 = 1 ∧
    energyScalingExp 2 = 0 ∧
    energyScalingExp 3 = -1 ∧
    energyScalingExp 3 < 0 := by
  decide

/-- Exact scaling exponent of enstrophy `Y(u) = ||grad u||_{L^2(R^d)}^2`:
    `Y(u_lambda) = lambda^(4 - d) * Y(u)`. -/
def enstrophyScalingExp (d : Int) : Int := 4 - d

theorem enstrophy_scaling_3d : enstrophyScalingExp 3 = 1 := by
  decide

/-- Prodi-Serrin-Ladyzhenskaya (LPS) criticality in dimension `d`:
    `2/q + d/p = 1`, cleared of denominators as `2*p + d*q = p*q`. -/
def isLPSCritical (d p q : Nat) : Prop :=
  0 < p ∧ 0 < q ∧ 2 * p + d * q = p * q

/-- Exact verification of all classic 3D LPS critical endpoints `(p, q)`
    (plus the `H^{1/2}` critical Sobolev scaling `2*s + d = 2 -> s = 1/2` in `d = 3`). -/
theorem lps_3d_classic_pairs :
    isLPSCritical 3 4 8 ∧
    isLPSCritical 3 5 5 ∧
    isLPSCritical 3 6 4 ∧
    isLPSCritical 3 9 3 ∧
    (¬ isLPSCritical 3 2 2) ∧
    (3 - 2 * 1 = 1) := by
  unfold isLPSCritical
  decide

/-- Under `d = 3`, any finite LPS critical pair `(p, q)` satisfies `p > 3` and `q > 2`. -/
theorem lps_3d_range {p q : Nat} (h : isLPSCritical 3 p q) :
    3 < p ∧ 2 < q := by
  obtain ⟨hp, hq, heq⟩ := h
  constructor
  · by_cases hle : p ≤ 3
    · exfalso
      have h1 : p * q ≤ 3 * q := Nat.mul_le_mul_right q hle
      omega
    · omega
  · by_cases hle : q ≤ 2
    · exfalso
      have h1 : p * q ≤ 2 * p := by
        have := Nat.mul_le_mul_left p hle
        rw [Nat.mul_comm p 2] at this
        exact this
      omega
    · omega

/-! ## Section 2: Exact 2D-vs-3D vortex-stretching dichotomy -/

/-- A 3D vector, defaulting to the original integer coordinates. -/
structure Vec3 (R : Type := Int) where
  x : R
  y : R
  z : R

/-- A 3x3 matrix representing the velocity gradient `grad u` (row `i`, col `j`). -/
structure Mat3 (R : Type := Int) where
  a11 : R
  a12 : R
  a13 : R
  a21 : R
  a22 : R
  a23 : R
  a31 : R
  a32 : R
  a33 : R

def Mat3.trace {R : Type} [Add R] (A : Mat3 R) : R := A.a11 + A.a22 + A.a33

def Mat3.mulVec {R : Type} [Add R] [Mul R] (A : Mat3 R) (v : Vec3 R) : Vec3 R :=
  ⟨A.a11 * v.x + A.a12 * v.y + A.a13 * v.z,
   A.a21 * v.x + A.a22 * v.y + A.a23 * v.z,
   A.a31 * v.x + A.a32 * v.y + A.a33 * v.z⟩

def Vec3.dot {R : Type} [Add R] [Mul R] (u v : Vec3 R) : R := u.x * v.x + u.y * v.y + u.z * v.z

/-- Exact 2D vanishing of vortex stretching: when `omega = (0, 0, w3)` and
    `d_3 u = 0` (`a13 = a23 = a33 = 0`), `(omega . grad) u = 0` identically. -/
theorem vortex_stretching_2d_zero (A : Mat3) (w3 : Int)
    (h13 : A.a13 = 0) (h23 : A.a23 = 0) (h33 : A.a33 = 0) :
    A.mulVec ⟨0, 0, w3⟩ = ⟨0, 0, 0⟩ ∧
    Vec3.dot ⟨0, 0, w3⟩ (A.mulVec ⟨0, 0, w3⟩) = 0 := by
  simp [Mat3.mulVec, Vec3.dot, h13, h23, h33]

/-- Explicit 3D divergence-free velocity gradient (`tr A = 0`) with strictly
    positive vortex stretching `omega . ((omega . grad) u) > 0`. -/
theorem vortex_stretching_3d_positive_witness :
    let A : Mat3 := ⟨-1, 0, 0, 0, -1, 0, 0, 0, 2⟩
    let omega : Vec3 := ⟨0, 0, 1⟩
    A.trace = 0 ∧ Vec3.dot omega (A.mulVec omega) = 2 ∧ 0 < Vec3.dot omega (A.mulVec omega) := by
  decide

/-! ### Stretching and tilting for the curl of the same gradient -/

section VortexGeometry
open Lean.Grind
variable {R : Type} [CommRing R]

def Vec3.normSq (u : Vec3 R) : R := u.dot u

def Vec3.cross (u v : Vec3 R) : Vec3 R :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- Vorticity for the convention Aᵢⱼ = ∂ⱼuᵢ. -/
def Mat3.curl (A : Mat3 R) : Vec3 R :=
  ⟨A.a32 - A.a23, A.a13 - A.a31, A.a21 - A.a12⟩

private def Mat3.row₁ (A : Mat3 R) : Vec3 R := ⟨A.a11, A.a12, A.a13⟩
private def Mat3.row₂ (A : Mat3 R) : Vec3 R := ⟨A.a21, A.a22, A.a23⟩
private def Mat3.row₃ (A : Mat3 R) : Vec3 R := ⟨A.a31, A.a32, A.a33⟩

/-- Squared Frobenius norm. -/
def Mat3.frobSq (A : Mat3 R) : R :=
  A.row₁.normSq + A.row₂.normSq + A.row₃.normSq

/-- Twice the symmetric strain tensor, A + Aᵀ. -/
def Mat3.twiceStrain (A : Mat3 R) : Mat3 R :=
  ⟨2 * A.a11, A.a12 + A.a21, A.a13 + A.a31,
   A.a12 + A.a21, 2 * A.a22, A.a23 + A.a32,
   A.a13 + A.a31, A.a23 + A.a32, 2 * A.a33⟩

private theorem lagrange_cross (w v : Vec3 R) :
    (w.cross v).normSq = w.normSq * v.normSq - (w.dot v)^2 := by
  simp only [Vec3.normSq, Vec3.cross, Vec3.dot]
  grind

private theorem strain_norm (A : Mat3 R) :
    A.twiceStrain.frobSq = 4 * A.frobSq - 2 * A.curl.normSq := by
  simp only [Mat3.frobSq, Mat3.row₁, Mat3.row₂, Mat3.row₃, Mat3.twiceStrain,
    Mat3.curl, Vec3.normSq, Vec3.dot]
  grind

-- The skew part annihilates its own axial vector.
private theorem strain_curl (A : Mat3 R) :
    A.twiceStrain.mulVec A.curl =
      let v := A.mulVec A.curl
      (⟨2 * v.x, 2 * v.y, 2 * v.z⟩ : Vec3 R) := by
  simp only [Mat3.mulVec, Mat3.twiceStrain, Mat3.curl, Vec3.mk.injEq]
  grind

-- U = r B − 2 w ⊗ v + p I with B = A + Aᵀ.
private def Mat3.transverse (A : Mat3 R) (r p : R) (w v : Vec3 R) : Mat3 R :=
  let B := A.twiceStrain
  ⟨r * B.a11 - 2 * w.x * v.x + p, r * B.a12 - 2 * w.x * v.y, r * B.a13 - 2 * w.x * v.z,
   r * B.a21 - 2 * w.y * v.x, r * B.a22 - 2 * w.y * v.y + p, r * B.a23 - 2 * w.y * v.z,
   r * B.a31 - 2 * w.z * v.x, r * B.a32 - 2 * w.z * v.y, r * B.a33 - 2 * w.z * v.z + p⟩

private theorem transverse_norm (A : Mat3 R) (r p : R) (w v : Vec3 R) :
    (A.transverse r p w v).frobSq =
      r^2 * A.twiceStrain.frobSq + 4 * w.normSq * v.normSq + 3 * p^2 -
      4 * r * (v.dot (A.twiceStrain.mulVec w)) + 4 * r * p * A.trace - 4 * p * (w.dot v) := by
  simp only [Mat3.transverse, Mat3.frobSq, Mat3.row₁, Mat3.row₂, Mat3.row₃,
    Mat3.twiceStrain, Mat3.mulVec, Mat3.trace, Vec3.normSq, Vec3.dot]
  grind

private theorem transverse_mul (A : Mat3 R) (r p : R) (w v : Vec3 R) :
    (A.transverse r p w v).mulVec w =
      let b := A.twiceStrain.mulVec w
      let q := p - 2 * w.dot v
      (⟨r * b.x + q * w.x, r * b.y + q * w.y, r * b.z + q * w.z⟩ : Vec3 R) := by
  simp only [Mat3.transverse, Mat3.mulVec, Vec3.dot, Vec3.mk.injEq]
  grind

private def Mat3.crossRowsSq (U : Mat3 R) (w : Vec3 R) : R :=
  (w.cross U.row₁).normSq + (w.cross U.row₂).normSq + (w.cross U.row₃).normSq

private theorem cross_rows (U : Mat3 R) (w : Vec3 R) :
    U.crossRowsSq w = w.normSq * U.frobSq - (U.mulVec w).normSq := by
  unfold Mat3.crossRowsSq Mat3.frobSq
  rw [lagrange_cross, lagrange_cross, lagrange_cross]
  have h : (U.mulVec w).normSq =
      (w.dot U.row₁)^2 + (w.dot U.row₂)^2 + (w.dot U.row₃)^2 := by
    simp only [Mat3.mulVec, Mat3.row₁, Mat3.row₂, Mat3.row₃, Vec3.normSq, Vec3.dot]
    grind
  rw [h]
  grind

/-- Squared residual of transverse strain. Each row of U is crossed with w,
    so only the action of U on the plane perpendicular to w contributes. -/
private def Mat3.transverseDefect (A : Mat3 R) : R :=
  let w := A.curl
  let v := A.mulVec w
  (A.transverse w.normSq (w.dot v) w v).crossRowsSq w

-- Lagrange's identity applied to the three rows gives a sum of nine squares.
-- Keeping w and v independent up to this step avoids expanding a degree-eight
-- polynomial in the entries of A. Here we use v = A w and (A + Aᵀ) w = 2 v.
private theorem transverse_identity (A : Mat3 R) (h : A.trace = 0) :
    let w := A.curl
    let v := A.mulVec w
    let W := w.normSq
    let P := w.dot v
    A.transverseDefect = 2 * W * ((2 * A.frobSq - W) * W^2 - 3 * P^2 - 4 * (w.cross v).normSq) := by
  have h₁ (v : Vec3 R) : v.dot ⟨2 * v.x, 2 * v.y, 2 * v.z⟩ = 2 * v.normSq := by
    simp only [Vec3.dot, Vec3.normSq]
    grind
  have h₂ (w v : Vec3 R) (r q : R) :
      (⟨r * (2 * v.x) + q * w.x, r * (2 * v.y) + q * w.y, r * (2 * v.z) + q * w.z⟩ : Vec3 R).normSq =
        4 * r^2 * v.normSq + 4 * r * q * w.dot v + q^2 * w.normSq := by
    simp only [Vec3.dot, Vec3.normSq]
    grind
  dsimp only [Mat3.transverseDefect]
  rw [cross_rows, transverse_norm, transverse_mul, strain_curl, strain_norm, h,
    h₁, lagrange_cross]
  dsimp only
  rw [h₂]
  grind

private theorem transverse_form (A : Mat3 R) (r p : R) (w v y z : Vec3 R) :
    y.dot ((A.transverse r p w v).mulVec z) =
      r * (y.dot (A.mulVec z) + z.dot (A.mulVec y)) -
      2 * (y.dot w) * (v.dot z) + p * (y.dot z) := by
  simp only [Mat3.transverse, Mat3.twiceStrain, Mat3.mulVec, Vec3.dot]
  grind

private theorem transverse_perp (A : Mat3 R) (p : R) (z : Vec3 R) :
    let w := A.curl
    ((A.transverse w.normSq p w (A.mulVec w)).mulVec z).dot w = p * (z.dot w) := by
  have hsymm (x y : Vec3 R) : x.dot y = y.dot x := by
    simp only [Vec3.dot]
    grind
  have h (w : Vec3 R) : w.dot (A.mulVec z) + z.dot (A.mulVec w) =
      z.dot (A.twiceStrain.mulVec w) := by
    simp only [Vec3.dot, Mat3.mulVec, Mat3.twiceStrain]
    grind
  have h₂ (v : Vec3 R) : z.dot ⟨2 * v.x, 2 * v.y, 2 * v.z⟩ = 2 * (v.dot z) := by
    simp only [Vec3.dot]
    grind
  dsimp only
  rw [hsymm _ A.curl, transverse_form, h, strain_curl, h₂, hsymm A.curl z]
  unfold Vec3.normSq
  grind

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

private theorem normSq_nonneg (v : Vec3 R) : 0 ≤ v.normSq := by
  have hx : 0 ≤ v.x^2 := OrderedRing.sq_nonneg
  have hy : 0 ≤ v.y^2 := OrderedRing.sq_nonneg
  have hz : 0 ≤ v.z^2 := OrderedRing.sq_nonneg
  simp only [Vec3.normSq, Vec3.dot, ← Semiring.pow_two]
  grind

private theorem normSq_zero {v : Vec3 R} (hv : v.normSq = 0) : v = ⟨0, 0, 0⟩ := by
  have h (a b c : R) (e : a^2 + b^2 + c^2 = 0) : a = 0 := by
    have hb : 0 ≤ b^2 := OrderedRing.sq_nonneg
    have hc : 0 ≤ c^2 := OrderedRing.sq_nonneg
    by_cases ha : a = 0
    · exact ha
    have := OrderedRing.sq_pos ha
    grind
  simp only [Vec3.normSq, Vec3.dot, ← Semiring.pow_two] at hv
  have hx := h v.x v.y v.z hv
  have hy := h v.y v.z v.x (by grind)
  have hz := h v.z v.x v.y (by grind)
  rw [show v = ⟨v.x, v.y, v.z⟩ from rfl, hx, hy, hz]

private theorem frobSq_nonneg (A : Mat3 R) : 0 ≤ A.frobSq := by
  have h₁ := normSq_nonneg A.row₁
  have h₂ := normSq_nonneg A.row₂
  have h₃ := normSq_nonneg A.row₃
  unfold Mat3.frobSq
  grind

private theorem defect_nonneg (A : Mat3 R) : 0 ≤ A.transverseDefect := by
  suffices ∀ (U : Mat3 R) (w : Vec3 R), 0 ≤ U.crossRowsSq w from this _ _
  intro U w
  have h₁ := normSq_nonneg (w.cross U.row₁)
  have h₂ := normSq_nonneg (w.cross U.row₂)
  have h₃ := normSq_nonneg (w.cross U.row₃)
  unfold Mat3.crossRowsSq
  grind

private theorem cancel_pos {x y : R} (hx : 0 < x) (h : x * y = 0) : y = 0 := by
  rcases LinearOrder.trichotomy 0 y with hy | hy | hy
  · have := OrderedRing.mul_pos hx hy
    grind
  · exact hy.symm
  · have := OrderedRing.mul_neg_of_pos_of_neg hx hy
    grind

-- A row is parallel to w iff it annihilates w-perpendicular vectors.
private theorem row_perp (w u : Vec3 R) (hw : 0 < w.normSq) :
    (w.cross u).normSq = 0 ↔ ∀ z : Vec3 R, z.dot w = 0 → u.dot z = 0 := by
  constructor
  · intro h z hz
    have e : (w.cross u).dot (w.cross z) =
        w.normSq * u.dot z - (w.dot u) * (z.dot w) := by
      simp only [Vec3.dot, Vec3.cross, Vec3.normSq]
      grind
    apply cancel_pos hw
    rw [normSq_zero h, hz] at e
    simp only [Vec3.dot, Semiring.zero_mul, Semiring.add_zero] at e ⊢
    grind
  · intro h
    let z := (w.cross u).cross w
    have hz : z.dot w = 0 := by
      simp only [z, Vec3.cross, Vec3.dot]
      grind
    rw [show (w.cross u).normSq = u.dot z from by
      simp only [z, Vec3.cross, Vec3.dot, Vec3.normSq]
      grind]
    exact h z hz

private theorem rows_perp (U : Mat3 R) (w : Vec3 R) (hw : 0 < w.normSq) :
    U.crossRowsSq w = 0 ↔ ∀ z : Vec3 R, z.dot w = 0 → U.mulVec z = ⟨0, 0, 0⟩ := by
  have hrows (z : Vec3 R) : U.mulVec z = ⟨U.row₁.dot z, U.row₂.dot z, U.row₃.dot z⟩ := rfl
  have h₁ := normSq_nonneg (w.cross U.row₁)
  have h₂ := normSq_nonneg (w.cross U.row₂)
  have h₃ := normSq_nonneg (w.cross U.row₃)
  unfold Mat3.crossRowsSq
  simp only [hrows, Vec3.mk.injEq]
  constructor
  · intro h z hz
    exact ⟨(row_perp w U.row₁ hw).mp (by grind) z hz,
           (row_perp w U.row₂ hw).mp (by grind) z hz,
           (row_perp w U.row₃ hw).mp (by grind) z hz⟩
  · intro h
    rw [(row_perp w U.row₁ hw).mpr (fun z hz => (h z hz).1),
        (row_perp w U.row₂ hw).mpr (fun z hz => (h z hz).2.1),
        (row_perp w U.row₃ hw).mpr (fun z hz => (h z hz).2.2),
        Semiring.add_zero, Semiring.add_zero]

-- Polarization on the transverse plane recovers the whole restricted operator.
private theorem transverse_zero (A : Mat3 R) (hw : 0 < A.curl.normSq) :
    let w := A.curl
    let P := w.dot (A.mulVec w)
    A.transverseDefect = 0 ↔
      ∀ z : Vec3 R, z.dot w = 0 → 2 * w.normSq * (z.dot (A.mulVec z)) + P * z.normSq = 0 := by
  let w := A.curl
  let v := A.mulVec w
  let P := w.dot v
  let U := A.transverse w.normSq P w v
  have hf (y z : Vec3 R) (hy : y.dot w = 0) :
      y.dot (U.mulVec z) =
        w.normSq * (y.dot (A.mulVec z) + z.dot (A.mulVec y)) + P * (y.dot z) := by
    unfold U
    rw [transverse_form, hy]
    grind
  have hq (z : Vec3 R) (hz : z.dot w = 0) :
      z.dot (U.mulVec z) = 2 * w.normSq * (z.dot (A.mulVec z)) + P * z.normSq := by
    rw [hf z z hz]
    unfold Vec3.normSq
    grind
  change U.crossRowsSq w = 0 ↔ _
  rw [rows_perp U w hw]
  constructor
  · intro h z hz
    rw [← hq z hz, h z hz]
    simp only [Vec3.dot, Semiring.mul_zero, Semiring.add_zero]
  · intro h z hz
    let y := U.mulVec z
    have hy : y.dot w = 0 := by
      change (U.mulVec z).dot w = 0
      rw [transverse_perp A P z, hz, Semiring.mul_zero]
    let s : Vec3 R := ⟨y.x + z.x, y.y + z.y, y.z + z.z⟩
    have hs : s.dot w = 0 := by
      simp only [s, Vec3.dot] at hy hz ⊢
      grind
    have he : s.dot (U.mulVec s) =
        y.dot (U.mulVec y) + z.dot (U.mulVec z) + y.dot (U.mulVec z) + z.dot (U.mulVec y) := by
      simp only [s, Mat3.mulVec, Vec3.dot]
      grind
    have hsymm : z.dot (U.mulVec y) = y.dot (U.mulVec z) := by
      have eq : z.dot y = y.dot z := by
        simp only [Vec3.dot]
        grind
      rw [hf z y hz, hf y z hy, eq]
      grind
    rw [hq s hs, hq y hy, hq z hz, h s hs, h y hy, h z hz, hsymm] at he
    apply normSq_zero
    change y.dot (U.mulVec z) = 0
    grind

-- The scalar correction measures departure from the optimal vorticity fraction.
private theorem cubic_balance (G W J : R) (Q : Prop) (hG : 0 ≤ G) (hW : 0 ≤ W)
    (h : J + (3 * W - 4 * G)^2 * (3 * W + 2 * G) ≤ 32 * G^3)
    (he : J + (3 * W - 4 * G)^2 * (3 * W + 2 * G) = 32 * G^3 ↔ Q) :
    J = 32 * G^3 ↔ 3 * W = 4 * G ∧ Q := by
  constructor
  · intro hj
    have hb : 3 * W = 4 * G := by
      by_cases e : 3 * W - 4 * G = 0
      · grind
      have hp : 0 < 3 * W + 2 * G := by grind
      have := OrderedRing.mul_pos (OrderedRing.sq_pos e) hp
      grind
    exact ⟨hb, he.mp (by rw [hb]; grind)⟩
  · rintro ⟨hb, hq⟩
    have := he.mpr hq
    rw [hb] at this
    grind

/-- Sharp joint estimate for stretching and tilting at a trace-free velocity gradient.
    For its own vorticity w, set W = |w|², G = |A|²_F and P = w · A w.
    The squared tilting term is |w × A w|². For w ≠ 0, equality in the
    corrected bound means that the strain restricted to w⊥ is isotropic.
    Saturating the uncorrected bound additionally requires 3 W = 4 G.
    At w = 0 the transverse condition is vacuous and the corrected bound
    is an equality. No division, normalization or spectral assumptions enter. -/
theorem ns3d_vortex_stretching_tilting_sharp (A : Mat3 R) (h : A.trace = 0) :
    let w := A.curl
    let W := w.normSq
    let G := A.frobSq
    let P := w.dot (A.mulVec w)
    let J := 81 * P^2 + 108 * (w.cross (A.mulVec w)).normSq
    let correction := (3 * W - 4 * G)^2 * (3 * W + 2 * G)
    let isotropic := ∀ z : Vec3 R, z.dot w = 0 → 2 * W * (z.dot (A.mulVec z)) + P * z.normSq = 0
    J ≤ 32 * G^3 ∧
    J + correction ≤ 32 * G^3 ∧
    (J + correction = 32 * G^3 ↔ isotropic) ∧
    (J = 32 * G^3 ↔ 3 * W = 4 * G ∧ isotropic) := by
  intro w W G P J correction isotropic
  have hW : 0 ≤ W := normSq_nonneg w
  have sharp : J + correction ≤ 32 * G^3 ∧ (J + correction = 32 * G^3 ↔ isotropic) := by
    rcases PartialOrder.le_iff_lt_or_eq.mp hW with hp | hz
    · -- The cubic remainder factors as
      -- 32 G³ − (3 W − 4 G)²(3 W + 2 G) = 27 W²(2 G − W).
      have e : 2 * W * (32 * G^3 - (J + correction)) = 27 * A.transverseDefect := by
        rw [transverse_identity A h]
        unfold correction J P G W w
        grind
      have hp₂ : 0 < 2 * W := by grind
      have hp₂₇ : (0 : R) < 27 := by grind
      have hi := transverse_zero A hp
      constructor
      · apply OrderedAdd.sub_nonneg_iff.mp
        apply LinearOrder.le_of_not_lt
        intro hn
        have hneg := OrderedRing.mul_neg_of_pos_of_neg hp₂ hn
        rw [e] at hneg
        exact Std.not_le_of_gt hneg
          (OrderedRing.mul_nonneg (Std.le_of_lt hp₂₇) (defect_nonneg A))
      · constructor
        · intro ht
          apply hi.mp
          apply cancel_pos hp₂₇
          rw [← e, ht]
          grind
        · intro ht
          rw [hi.mpr ht, Semiring.mul_zero] at e
          have := cancel_pos hp₂ e
          grind
    · have hw := normSq_zero hz.symm
      have he : J + correction = 32 * G^3 := by
        unfold J correction W P
        rw [hw]
        simp only [Vec3.normSq, Vec3.dot, Vec3.cross]
        grind
      have hi : isotropic := by
        intro z _
        unfold W P
        rw [hw]
        simp only [Vec3.normSq, Vec3.dot]
        grind
      exact ⟨by rw [he]; exact Std.le_refl _, iff_of_true he hi⟩
  have hG : 0 ≤ G := frobSq_nonneg A
  have hc : 0 ≤ correction :=
    OrderedRing.mul_nonneg OrderedRing.sq_nonneg (by grind)
  have hJ : J ≤ 32 * G^3 := by
    have := sharp.1
    grind
  exact ⟨hJ, sharp.1, sharp.2, cubic_balance G W J isotropic hG hW sharp.1 sharp.2⟩

end VortexGeometry

-- Exact sharpness witnesses over the integers. Each of the first two saturates
-- the cubic estimate with only one of the two production terms nonzero.
example :
    let A : Mat3 := ⟨-1, -3, 4, 5, -1, 0, 0, 4, 2⟩
    let w := A.curl
    let P := w.dot (A.mulVec w)
    A.trace = 0 ∧ P = 384 ∧ (w.cross (A.mulVec w)).normSq = 0 ∧
      81 * P^2 = 32 * A.frobSq^3 := by decide

example :
    let A : Mat3 := ⟨0, -2, 1, 2, 0, 1, 1, 1, 0⟩
    let w := A.curl
    let L := (w.cross (A.mulVec w)).normSq
    A.trace = 0 ∧ w.dot (A.mulVec w) = 0 ∧ L = 512 ∧
      108 * L = 32 * A.frobSq^3 := by decide

-- The correction also has optimal coefficient, even with both terms active.
example :
    let A : Mat3 := ⟨-1, -1, 1, 1, -1, 2, 1, 2, 2⟩
    let w := A.curl
    let P := w.dot (A.mulVec w)
    let L := (w.cross (A.mulVec w)).normSq
    let C := (3 * w.normSq - 4 * A.frobSq)^2 * (3 * w.normSq + 2 * A.frobSq)
    A.trace = 0 ∧ P = 8 ∧ L = 80 ∧ C = 172800 ∧
      81 * P^2 + 108 * L + C = 32 * A.frobSq^3 := by decide

/-! ### Vorticity in the strain eigenframe -/

section StrainEigenframe
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Determinant of a 3 by 3 matrix. -/
def Mat3.det (B : Mat3 R) : R :=
  B.a11 * (B.a22 * B.a33 - B.a23 * B.a32) -
  B.a12 * (B.a21 * B.a33 - B.a23 * B.a31) +
  B.a13 * (B.a21 * B.a32 - B.a22 * B.a31)

-- Eliminate the third diagonal entry before doing any polynomial arithmetic.
private def strainFrame (a b f g k : R) : Mat3 R :=
  ⟨a, f, g, f, b, k, g, k, -(a + b)⟩

private def halfTraceSq (a b f g k : R) : R :=
  a^2 + a * b + b^2 + f^2 + g^2 + k^2

private theorem strain_parameters (A : Mat3 R) (h : A.trace = 0) :
    ∃ a b f g k : R, A.twiceStrain = strainFrame a b f g k ∧
      2 * A.frobSq - A.curl.normSq = halfTraceSq a b f g k := by
  refine ⟨2 * A.a11, 2 * A.a22, A.a12 + A.a21, A.a13 + A.a31, A.a23 + A.a32, ?_, ?_⟩
  · simp only [Mat3.trace, Mat3.twiceStrain, strainFrame, Mat3.mk.injEq] at *
    grind
  · simp only [Mat3.trace, Mat3.frobSq, Mat3.row₁, Mat3.row₂, Mat3.row₃, Mat3.curl,
      Vec3.normSq, Vec3.dot, halfTraceSq] at *
    grind

-- The entries of the Gram matrix of w, Bw, B²w reduce to three moments.
private theorem strain_moments (a b f g k : R) (w : Vec3 R) :
    let B := strainFrame a b f g k
    let c := halfTraceSq a b f g k
    let v := B.mulVec w
    let u := B.mulVec v
    w.dot u = v.normSq ∧
    v.dot u = c * w.dot v + B.det * w.normSq ∧
    u.normSq = c * v.normSq + B.det * w.dot v := by
  simp only [strainFrame, halfTraceSq, Mat3.mulVec, Mat3.det, Vec3.normSq, Vec3.dot]
  grind

-- Evaluate C = T(3B² − 2cI) + H B on a vector with successive images v and u.
private def momentResidual (c T H : R) (w v u : Vec3 R) : Vec3 R :=
  ⟨T * (3 * u.x - 2 * c * w.x) + H * v.x,
   T * (3 * u.y - 2 * c * w.y) + H * v.y,
   T * (3 * u.z - 2 * c * w.z) + H * v.z⟩

private theorem moment_squares (a b f g k T H : R) :
    let B := strainFrame a b f g k
    let c := halfTraceSq a b f g k
    let C := fun x => momentResidual c T H x (B.mulVec x) (B.mulVec (B.mulVec x))
    2 * (3 * c^2 * T^2 + 9 * B.det * T * H + c * H^2) =
      (C ⟨1, 0, 0⟩).normSq + (C ⟨0, 1, 0⟩).normSq + (C ⟨0, 0, 1⟩).normSq := by
  simp only [momentResidual, strainFrame, halfTraceSq, Mat3.mulVec, Mat3.det,
    Vec3.normSq, Vec3.dot, Semiring.mul_zero, Semiring.mul_one,
    Semiring.add_zero]
  grind

private theorem gram_volume (w v u : Vec3 R) :
    ((w.cross v).dot u)^2 =
      w.normSq * v.normSq * u.normSq + 2 * w.dot v * w.dot u * v.dot u -
      w.normSq * (v.dot u)^2 - v.normSq * (w.dot u)^2 - u.normSq * (w.dot v)^2 := by
  simp only [Vec3.cross, Vec3.normSq, Vec3.dot]
  grind

private theorem residual_norm (c T H : R) (w v u : Vec3 R) :
    (momentResidual c T H w v u).normSq =
      9 * T^2 * u.normSq + H^2 * v.normSq + 4 * c^2 * T^2 * w.normSq +
      6 * T * H * v.dot u - 12 * c * T^2 * w.dot u - 4 * c * T * H * w.dot v := by
  simp only [momentResidual, Vec3.normSq, Vec3.dot]
  grind

-- Keep all three vectors opaque when collecting the invariant polynomials.
private theorem moment_gap (c d : R) (w v u : Vec3 R) (h₁ : w.dot u = v.normSq)
    (h₂ : v.dot u = c * w.dot v + d * w.normSq)
    (h₃ : u.normSq = c * v.normSq + d * w.dot v) :
    let W := w.normSq
    let T := w.dot v
    let H := 2 * c * W - 3 * v.normSq
    let F := 3 * c^2 * T^2 + 9 * d * T * H + c * H^2
    let Δ := 4 * c^3 - 27 * d^2
    Δ * W^3 = 27 * ((w.cross v).dot u)^2 + W * F +
      3 * (momentResidual c T H w v u).normSq := by
  dsimp only
  rw [gram_volume, residual_norm, h₁, h₂, h₃]
  grind

-- Detect the remaining equality cases when the three vectors are dependent.
private theorem residual_axis (c d : R) (w v u : Vec3 R) (h₁ : w.dot u = v.normSq)
    (h₂ : v.dot u = c * w.dot v + d * w.normSq)
    (h₃ : u.normSq = c * v.normSq + d * w.dot v) :
    let W := w.normSq
    let T := w.dot v
    let H := 2 * c * W - 3 * v.normSq
    let F := 3 * c^2 * T^2 + 9 * d * T * H + c * H^2
    let Δ := 4 * c^3 - 27 * d^2
    let r := momentResidual c T H w v u
    3 * Δ * (w.cross v).normSq =
      2 * c * (Δ * W^2 - F) - 6 * c^2 * r.dot v + 27 * d * r.dot u := by
  have hv (T H : R) : (momentResidual c T H w v u).dot v =
      T * (3 * v.dot u - 2 * c * w.dot v) + H * v.normSq := by
    simp only [momentResidual, Vec3.normSq, Vec3.dot]
    grind
  have hu (T H : R) : (momentResidual c T H w v u).dot u =
      T * (3 * u.normSq - 2 * c * w.dot u) + H * v.dot u := by
    simp only [momentResidual, Vec3.normSq, Vec3.dot]
    grind
  dsimp only
  rw [lagrange_cross, hv, hu, h₁, h₂, h₃]
  grind

private theorem residual_of_axis (B : Mat3 R) (c : R) (w : Vec3 R)
    (hz : w.cross (B.mulVec w) = ⟨0, 0, 0⟩) :
    let v := B.mulVec w
    momentResidual c (w.dot v) (2 * c * w.normSq - 3 * v.normSq) w v (B.mulVec v) =
      ⟨0, 0, 0⟩ := by
  let v := B.mulVec w
  have e :
      momentResidual c (w.dot v) (2 * c * w.normSq - 3 * v.normSq) w v (B.mulVec v) =
        let n := w.cross v
        let x := B.mulVec (n.cross v)
        let y := n.cross w
        ⟨3 * x.x + 2 * c * y.x, 3 * x.y + 2 * c * y.y, 3 * x.z + 2 * c * y.z⟩ := by
    clear hz
    simp only [v, momentResidual, Vec3.normSq, Vec3.dot, Vec3.cross, Mat3.mulVec, Vec3.mk.injEq]
    grind
  dsimp only
  rw [e]
  unfold v
  rw [hz]
  simp only [Vec3.cross, Mat3.mulVec, Vec3.mk.injEq]
  grind

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

private theorem cancel_ne {x y : R} (hx : x ≠ 0) (h : x * y = 0) : y = 0 := by
  apply cancel_pos (OrderedRing.sq_pos hx)
  rw [Semiring.pow_two, Semiring.mul_assoc, h, Semiring.mul_zero]

private theorem moment_nonneg (a b f g k T H : R) :
    let c := halfTraceSq a b f g k
    let d := (strainFrame a b f g k).det
    0 ≤ 3 * c^2 * T^2 + 9 * d * T * H + c * H^2 := by
  have s (x y z : Vec3 R) (q : R)
      (e : 2 * q = x.normSq + y.normSq + z.normSq) : 0 ≤ q := by
    have := normSq_nonneg x
    have := normSq_nonneg y
    have := normSq_nonneg z
    grind
  exact s _ _ _ _ (moment_squares a b f g k T H)

-- When the volume is nonzero, the two coefficients are detected separately.
private theorem residual_independent (c T H : R) (w v u : Vec3 R)
    (hk : (w.cross v).dot u ≠ 0)
    (hr : momentResidual c T H w v u = ⟨0, 0, 0⟩) : T = 0 ∧ H = 0 := by
  have e : (w.cross v).dot u * (3 * T) = (w.cross v).dot (momentResidual c T H w v u) ∧
      (w.cross v).dot u * H = (u.cross w).dot (momentResidual c T H w v u) := by
    clear hr hk
    simp only [momentResidual, Vec3.dot, Vec3.cross]
    grind
  rw [hr] at e
  simp only [Vec3.dot, Semiring.mul_zero, Semiring.add_zero] at e
  have := cancel_ne hk e.1
  exact ⟨by grind, cancel_ne hk e.2⟩

private theorem residual_dependent (c d Δ W F K : R) (n r v u : Vec3 R)
    (hΔ : Δ ≠ 0) (hW : W ≠ 0) (hk : K = 0) (hr : r = ⟨0, 0, 0⟩)
    (he : 27 * K^2 + W * F = Δ * W^3)
    (ha : 3 * Δ * n.normSq =
      2 * c * (Δ * W^2 - F) - 6 * c^2 * r.dot v + 27 * d * r.dot u) :
    n = ⟨0, 0, 0⟩ := by
  have hF : Δ * W^2 - F = 0 := by
    apply cancel_ne hW
    rw [hk] at he
    grind
  rw [hr, hF] at ha
  simp only [Vec3.dot, Semiring.zero_mul, Semiring.add_zero, Semiring.mul_zero] at ha
  apply normSq_zero
  apply cancel_ne hΔ
  grind

/-- Sharp discriminant bound for the oriented volume K of w, Bw, B²w.
    Here w is the actual curl, B = A + Aᵀ and det(tI − B) = t³ − ct − d.
    For simple spectrum, equality requires balanced moments T = H = 0
    (equal squared vorticity components in an orthonormal strain eigenbasis).
    Including the nonnegative correction W F also allows eigenvector alignment.
    The statement requires neither a chosen eigenbasis nor division. -/
theorem ns3d_strain_vorticity_eigenframe_sharp (A : Mat3 R) (h : A.trace = 0) :
    let w := A.curl
    let B := A.twiceStrain
    let v := B.mulVec w
    let u := B.mulVec v
    let W := w.normSq
    let c := 2 * A.frobSq - W
    let d := B.det
    let Δ := 4 * c^3 - 27 * d^2
    let K := (w.cross v).dot u
    let T := w.dot v
    let H := 2 * c * W - 3 * v.normSq
    let F := 3 * c^2 * T^2 + 9 * d * T * H + c * H^2
    0 ≤ F ∧
    27 * K^2 ≤ Δ * W^3 ∧
    27 * K^2 + W * F ≤ Δ * W^3 ∧
    (27 * K^2 = Δ * W^3 ↔ Δ = 0 ∨ (T = 0 ∧ H = 0)) ∧
    (27 * K^2 + W * F = Δ * W^3 ↔ Δ = 0 ∨ (T = 0 ∧ H = 0) ∨ w.cross v = ⟨0, 0, 0⟩) := by
  intro w B v u W c d Δ K T H F
  let r := momentResidual c T H w v u
  obtain ⟨a, b, f, g, k, eB, ec⟩ := strain_parameters A h
  change B = _ at eB
  change c = _ at ec
  have hm : w.dot u = v.normSq ∧ v.dot u = c * T + d * W ∧ u.normSq = c * v.normSq + d * T := by
    unfold u T v d
    rw [eB, ec]
    exact strain_moments a b f g k A.curl
  have hF : 0 ≤ F := by
    unfold F d
    rw [eB, ec]
    exact moment_nonneg a b f g k T H
  have gap : Δ * W^3 = 27 * K^2 + W * F + 3 * r.normSq :=
    moment_gap c d w v u hm.1 hm.2.1 hm.2.2
  have hwf : 0 ≤ W * F := OrderedRing.mul_nonneg (normSq_nonneg w) hF
  have hr : 0 ≤ r.normSq := normSq_nonneg r
  have hk : 0 ≤ K^2 := OrderedRing.sq_nonneg
  have balanced (ht : T = 0) (hh : H = 0) : F = 0 ∧ r.normSq = 0 := by
    unfold F r
    rw [ht, hh]
    simp only [momentResidual, Vec3.normSq, Vec3.dot]
    grind
  have still (hz : W = 0) : T = 0 ∧ H = 0 := by
    have ew : w = ⟨0, 0, 0⟩ := normSq_zero hz
    unfold T H v
    rw [hz, ew]
    simp only [Mat3.mulVec, Vec3.normSq, Vec3.dot]
    grind
  refine ⟨hF, by grind, by grind, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro he
    by_cases hΔ : Δ = 0
    · exact Or.inl hΔ
    right
    by_cases hz : W = 0
    · exact still hz
    have hK : K ≠ 0 := by
      intro e
      have e₁ : W * (W * (W * Δ)) = 0 := by
        rw [e] at he
        grind
      exact hΔ (cancel_ne hz (cancel_ne hz (cancel_ne hz e₁)))
    exact residual_independent c T H w v u hK (normSq_zero (by grind : r.normSq = 0))
  · rintro (hΔ | ⟨ht, hh⟩)
    · rw [hΔ] at gap ⊢
      grind
    · have := balanced ht hh
      grind
  · intro he
    by_cases hΔ : Δ = 0
    · exact Or.inl hΔ
    right
    by_cases hz : W = 0
    · exact Or.inl (still hz)
    have er : r = ⟨0, 0, 0⟩ := normSq_zero (by grind)
    by_cases hK : K = 0
    · exact Or.inr (residual_dependent c d Δ W F K (w.cross v) r v u hΔ hz hK er he
        (residual_axis c d w v u hm.1 hm.2.1 hm.2.2))
    · exact Or.inl (residual_independent c T H w v u hK er)
  · rintro (hΔ | ⟨ht, hh⟩ | ha)
    · rw [hΔ] at gap ⊢
      grind
    · have := balanced ht hh
      grind
    · have er : r = ⟨0, 0, 0⟩ := residual_of_axis B c w ha
      rw [er] at gap
      simp only [Vec3.normSq, Vec3.dot, Semiring.add_zero, Semiring.mul_zero] at gap
      exact gap.symm

end StrainEigenframe

-- The same simple strain spectrum gives sharpness of both coefficients.
-- Balanced squared components force the coefficient of K² to be at most 27.
example :
    let A : Mat3 := ⟨1, -1, 1, 1, 2, -1, -1, 1, -3⟩
    let w := A.curl
    let B := A.twiceStrain
    let v := B.mulVec w
    let c := 2 * A.frobSq - w.normSq
    let Δ := 4 * c^3 - 27 * B.det^2
    let K := (w.cross v).dot (B.mulVec v)
    A.trace = 0 ∧ Δ = 25600 ∧ K = 1280 ∧ w.dot v = 0 ∧
      2 * c * w.normSq = 3 * v.normSq ∧ 27 * K^2 = Δ * w.normSq^3 := by decide

-- An aligned curl saturates the correction with nonzero W F.
example :
    let A : Mat3 := ⟨1, -1, 0, 1, 2, 0, 0, 0, -3⟩
    let w := A.curl
    let B := A.twiceStrain
    let v := B.mulVec w
    let W := w.normSq
    let c := 2 * A.frobSq - W
    let Δ := 4 * c^3 - 27 * B.det^2
    let T := w.dot v
    let H := 2 * c * W - 3 * v.normSq
    let F := 3 * c^2 * T^2 + 9 * B.det * T * H + c * H^2
    A.trace = 0 ∧ (w.cross v).normSq = 0 ∧ Δ = 25600 ∧
      W * F = 1638400 ∧ W * F = Δ * W^3 := by decide

-- The old data (G, W, P, L) do not determine the discriminant or the volume.
-- The repeated spectrum and the strict case even have the same w and Aw.
example :
    let A : Mat3 := ⟨-1, 0, 2, 2, -1, 2, 2, 2, 2⟩
    let D : Mat3 := ⟨0, -1, 2, 1, -2, 2, 2, 2, 2⟩
    let data := fun (M : Mat3) =>
      let w := M.curl
      let v := M.mulVec w
      (M.trace, M.frobSq, w.normSq, w.dot v, (w.cross v).normSq)
    let volume := fun (M : Mat3) =>
      let w := M.curl
      let B := M.twiceStrain
      let v := B.mulVec w
      let c := 2 * M.frobSq - w.normSq
      (4 * c^3 - 27 * B.det^2, (w.cross v).dot (B.mulVec v))
    data A = (0, 26, 4, 8, 128) ∧ data D = data A ∧
      volume A = (0, 0) ∧ volume D = (331776, -512) := by decide

/-! ### Cubic strain at fixed vortex stretching and tilting -/

section CubicStrain
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Trace of B³, contracting row i with B applied to column i. -/
def Mat3.traceCube (B : Mat3 R) : R :=
  B.row₁.dot (B.mulVec ⟨B.a11, B.a21, B.a31⟩) +
  B.row₂.dot (B.mulVec ⟨B.a12, B.a22, B.a32⟩) +
  B.row₃.dot (B.mulVec ⟨B.a13, B.a23, B.a33⟩)

private theorem strain_trace_cube (a b f g k : R) :
    let B := strainFrame a b f g k
    B.traceCube = 3 * B.det := by
  simp only [Mat3.traceCube, Mat3.row₁, Mat3.row₂, Mat3.row₃, Mat3.mulVec,
    Vec3.dot, Mat3.det, strainFrame]
  grind

-- Complete the square in d in the Gram determinant of w, Bw, B²w.
-- Keeping the three vectors separate avoids expanding the gradient entries.
private theorem cubic_strain_gap (c d : R) (w v u : Vec3 R)
    (h₁ : w.dot u = v.normSq)
    (h₂ : v.dot u = c * w.dot v + d * w.normSq)
    (h₃ : u.normSq = c * v.normSq + d * w.dot v) :
    let W := w.normSq
    let T := w.dot v
    let N := (w.cross v).normSq
    let K := (w.cross v).dot u
    (2 * d * W^3 + T * (2 * c * W^2 - 2 * T^2 - 3 * N))^2 + 4 * W^3 * K^2 =
      N^2 * (4 * c * W^2 - 3 * T^2 - 4 * N) := by
  dsimp only
  rw [lagrange_cross, gram_volume, h₁, h₂, h₃]
  grind

private theorem curl_moments (A : Mat3 R) :
    let w := A.curl
    let v := A.twiceStrain.mulVec w
    w.dot v = 2 * w.dot (A.mulVec w) ∧
      (w.cross v).normSq = 4 * (w.cross (A.mulVec w)).normSq := by
  dsimp only
  rw [strain_curl]
  simp only [Vec3.normSq, Vec3.dot, Vec3.cross]
  grind

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

/-- Sharp two-sided constraint on C = tr(B³) for B = A + Aᵀ, at fixed
    gradient energy, squared curl W, stretching P and squared tilting L.
    For W ≠ 0 the endpoints coincide if L or the transverse defect D vanishes.
    Equality holds exactly when w, Bw, B²w have zero oriented volume K.
    No normalization of the curl or choice of principal axes is required. -/
theorem ns3d_cubic_strain_stretching_sharp (A : Mat3 R) (h : A.trace = 0) :
    let w := A.curl
    let W := w.normSq
    let P := w.dot (A.mulVec w)
    let L := (w.cross (A.mulVec w)).normSq
    let c := 2 * A.frobSq - W
    let B := A.twiceStrain
    let C := B.traceCube
    let v := B.mulVec w
    let K := (w.cross v).dot (B.mulVec v)
    let D := c * W^2 - 3 * P^2 - 4 * L
    let M := C * W^3 + 6 * P * (c * W^2 - 4 * P^2 - 6 * L)
    0 ≤ D ∧
    M^2 ≤ 144 * L^2 * D ∧
    (M^2 = 144 * L^2 * D ↔ K = 0) ∧
    M^2 + 9 * W^3 * K^2 = 144 * L^2 * D := by
  intro w W P L c B C v K D M
  have hD : 0 ≤ D := by
    have hi := (ns3d_vortex_stretching_tilting_sharp A h).2.1
    unfold D c W P L w
    grind
  obtain ⟨a, b, f, g, k, eB, ec⟩ := strain_parameters A h
  change B = _ at eB
  change c = _ at ec
  have hC : C = 3 * B.det := by
    unfold C
    rw [eB]
    exact strain_trace_cube a b f g k
  have gap : M^2 + 9 * W^3 * K^2 = 144 * L^2 * D := by
    let u := B.mulVec v
    have hm : w.dot u = v.normSq ∧ v.dot u = c * w.dot v + B.det * W ∧
        u.normSq = c * v.normSq + B.det * w.dot v := by
      unfold u v
      rw [eB, ec]
      exact strain_moments a b f g k w
    have hg := cubic_strain_gap c B.det w v u hm.1 hm.2.1 hm.2.2
    have hv : w.dot v = 2 * P ∧ (w.cross v).normSq = 4 * L := curl_moments A
    dsimp only at hg
    rw [hv.1, hv.2] at hg
    unfold M D K W
    rw [hC]
    unfold u at hg
    grind
  have hW : 0 ≤ W := normSq_nonneg w
  have hw₃ : 0 ≤ W^3 := by
    rw [show W^3 = W^2 * W by grind]
    exact OrderedRing.mul_nonneg OrderedRing.sq_nonneg hW
  have hk : 0 ≤ W^3 * K^2 := OrderedRing.mul_nonneg hw₃ OrderedRing.sq_nonneg
  refine ⟨hD, by grind, ⟨?_, ?_⟩, gap⟩
  · intro he
    by_cases hz : W = 0
    · have ew : w = ⟨0, 0, 0⟩ := normSq_zero hz
      unfold K
      rw [ew]
      simp only [Vec3.cross, Vec3.dot]
      grind
    have e : W * (W * (W * (K * K))) = 0 := by grind
    have e₂ := cancel_ne hz (cancel_ne hz (cancel_ne hz e))
    by_cases hK : K = 0
    · exact hK
    exact cancel_ne hK e₂
  · intro he
    rw [he] at gap
    grind

end CubicStrain

-- Vary (x,y) on a circle to keep W, P, L and c fixed. The centered cubic
-- is proportional to x and the oriented volume to y. This parametrization
-- uses the gradient's own curl throughout, including at the two endpoints.
private theorem cubic_strain_family {R : Type} [Lean.Grind.CommRing R] (a b z x y : R) :
    let A : Mat3 R := ⟨2 * a, b, 0, b, -a + x, y - z, 0, y + z, -a - x⟩
    let w := A.curl
    let W := w.normSq
    let P := w.dot (A.mulVec w)
    let L := (w.cross (A.mulVec w)).normSq
    let c := 2 * A.frobSq - W
    let B := A.twiceStrain
    let v := B.mulVec w
    let K := (w.cross v).dot (B.mulVec v)
    let D := c * W^2 - 3 * P^2 - 4 * L
    let M := B.traceCube * W^3 + 6 * P * (c * W^2 - 4 * P^2 - 6 * L)
    A.trace = 0 ∧ W = 4 * z^2 ∧ P = 8 * a * z^2 ∧ L = 16 * b^2 * z^4 ∧
    c = 4 * (3 * a^2 + b^2 + x^2 + y^2) ∧ D = 64 * z^4 * (x^2 + y^2) ∧
    M = 1536 * b^2 * z^6 * x ∧ K = 64 * b^2 * z^3 * y := by
  simp only [Mat3.trace, Mat3.curl, Mat3.mulVec, Mat3.frobSq, Mat3.traceCube,
    Mat3.row₁, Mat3.row₂, Mat3.row₃, Mat3.twiceStrain, Vec3.normSq, Vec3.dot,
    Vec3.cross, Lean.Grind.Semiring.mul_zero, Lean.Grind.Semiring.zero_mul,
    Lean.Grind.Semiring.add_zero]
  grind

section CubicAttainment
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

private theorem solve_scale {q : R} (hq : 0 < q) (t : R) : ∃ s : R, q * s = t := by
  refine ⟨q⁻¹ * t, ?_⟩
  rw [← Semiring.mul_assoc, Field.mul_inv_cancel (by grind : q ≠ 0), Semiring.one_mul]

-- Choose the two transverse entries on their circle, including the case L = 0.
private theorem transverse_circle (root : ∀ t : R, 0 ≤ t → ∃ r : R, r^2 = t)
    (W L D M : R) (hw : 0 < W) (hl : 0 ≤ L) (hd : 0 ≤ D)
    (hm : M^2 ≤ 144 * L^2 * D) :
    ∃ x y : R, 4 * W^2 * (x^2 + y^2) = D ∧ 24 * L * W * x = M := by
  have ht : ∃ t : R, 12 * L * t = M ∧ t^2 ≤ D := by
    rcases PartialOrder.le_iff_lt_or_eq.mp hl with hp | hz
    · obtain ⟨t, he⟩ := solve_scale (by grind : 0 < 12 * L) M
      refine ⟨t, he, LinearOrder.le_of_not_lt ?_⟩
      intro hn
      have hq := OrderedRing.sq_pos (by grind : 12 * L ≠ 0)
      have := OrderedRing.mul_neg_of_pos_of_neg hq
        (show D - t^2 < 0 by grind)
      rw [← he] at hm
      grind
    · have hM : M = 0 := by
        by_cases e : M = 0
        · exact e
        have := OrderedRing.sq_pos e
        rw [← hz] at hm
        grind
      exact ⟨0, by grind, by grind⟩
  obtain ⟨t, he, ht⟩ := ht
  obtain ⟨s, hs⟩ := root (D - t^2) (OrderedAdd.sub_nonneg_iff.mpr ht)
  obtain ⟨x, hx⟩ := solve_scale (by grind : 0 < 2 * W) t
  obtain ⟨y, hy⟩ := solve_scale (by grind : 0 < 2 * W) s
  rw [← hy, ← hx] at hs
  rw [← hx] at he
  exact ⟨x, y, by grind, by grind⟩

-- The converse requires square roots and division only for constructing A.
-- For every admissible C the resulting gradient realizes all five data exactly.
private theorem cubic_strain_attainment (root : ∀ t : R, 0 ≤ t → ∃ r : R, r^2 = t)
    (G W P L C : R) (hw : 0 < W) (hl : 0 ≤ L) :
    let c := 2 * G - W
    let D := c * W^2 - 3 * P^2 - 4 * L
    let M := C * W^3 + 6 * P * (c * W^2 - 4 * P^2 - 6 * L)
    0 ≤ D → M^2 ≤ 144 * L^2 * D →
    ∃ A : Mat3 R, A.trace = 0 ∧ A.frobSq = G ∧ A.curl.normSq = W ∧
      A.curl.dot (A.mulVec A.curl) = P ∧ (A.curl.cross (A.mulVec A.curl)).normSq = L ∧
      A.twiceStrain.traceCube = C := by
  intro c D M hd hm
  obtain ⟨x, y, hD, hM⟩ := transverse_circle root W L D M hw hl hd hm
  obtain ⟨u, hu⟩ := root W (Std.le_of_lt hw)
  obtain ⟨v, hv⟩ := root L hl
  obtain ⟨z, hz⟩ := solve_scale (by grind : (0 : R) < 2) u
  obtain ⟨a, ha⟩ := solve_scale (by grind : 0 < 2 * W) P
  obtain ⟨b, hb⟩ := solve_scale hw v
  rw [← hz] at hu
  rw [← hb] at hv
  have eW : 4 * z^2 = W := by grind
  have eP : 8 * a * z^2 = P := by
    rw [← eW] at ha
    grind
  have eL : 16 * b^2 * z^4 = L := by
    rw [← eW] at hv
    grind
  have eD : 64 * z^4 * (x^2 + y^2) = D := by
    rw [← eW] at hD
    grind
  have eM : 1536 * b^2 * z^6 * x = M := by
    rw [← eW, ← eL] at hM
    grind
  let A : Mat3 R := ⟨2 * a, b, 0, b, -a + x, y - z, 0, y + z, -a - x⟩
  obtain ⟨htr, h₁, h₂, h₃, _, h₄, h₅, _⟩ := cubic_strain_family a b z x y
  have hW : A.curl.normSq = W := h₁.trans eW
  have hP : A.curl.dot (A.mulVec A.curl) = P := h₂.trans eP
  have hL : (A.curl.cross (A.mulVec A.curl)).normSq = L := h₃.trans eL
  rw [hW, hP, hL, eD] at h₄
  have hG : A.frobSq = G := by
    unfold D c at h₄
    have he : W * (W * (A.frobSq - G)) = 0 := by grind
    have := cancel_pos hw (cancel_pos hw he)
    grind
  refine ⟨A, htr, hG, hW, hP, hL, ?_⟩
  rw [hW, hP, hL, hG, eM] at h₅
  unfold M c at h₅
  have he : W * (W * (W * (A.twiceStrain.traceCube - C))) = 0 := by grind
  have := cancel_pos hw (cancel_pos hw (cancel_pos hw he))
  grind

end CubicAttainment

-- Two endpoints and the midpoint at identical nonzero stretching and tilting.
example :
    let A : Mat3 := ⟨2, 2, 0, 2, -3, -1, 0, 1, 1⟩
    let B : Mat3 := ⟨2, 2, 0, 2, -1, 1, 0, 3, -1⟩
    let C : Mat3 := ⟨2, 2, 0, 2, 1, -1, 0, 1, -3⟩
    let data := fun (U : Mat3) =>
      let w := U.curl
      let q := U.mulVec w
      (U.trace, U.frobSq, w.normSq, w.dot q, (w.cross q).normSq)
    let cubic := fun (U : Mat3) =>
      let w := U.curl
      let S := U.twiceStrain
      let v := S.mulVec w
      (S.traceCube, (w.cross v).dot (S.mulVec v))
    data A = (0, 24, 4, 8, 64) ∧ data B = data A ∧ data C = data A ∧
    cubic A = (-240, 0) ∧ cubic B = (-48, 512) ∧ cubic C = (144, 0) := by decide

/-! ### Lamb-vector strain and convective acceleration at fixed helicity -/

section LambVector
open Lean.Grind
variable {R : Type} [CommRing R]

-- Polarized cofactor identity for a trace-free symmetric matrix. Keep x
-- independent of w until the orthogonality terms have disappeared.
private theorem strain_plane (a b f g k : R) (w x : Vec3 R) :
    let B := strainFrame a b f g k
    let c := halfTraceSq a b f g k
    let v := B.mulVec w
    let z := B.mulVec x
    w.normSq * z.normSq + x.normSq * v.normSq - c * w.normSq * x.normSq +
      w.dot v * x.dot z - (w.dot z)^2 = w.dot x * (2 * v.dot z - c * w.dot x) := by
  simp only [strainFrame, halfTraceSq, Mat3.mulVec, Vec3.normSq, Vec3.dot]
  grind

-- For x perpendicular to the curl, the two transverse strain components
-- exhaust the V3 defect, even when x or w vanishes.
private theorem strain_plane_gap (A : Mat3 R) (h : A.trace = 0)
    (x : Vec3 R) (hx : A.curl.dot x = 0) :
    let w := A.curl
    let W := w.normSq
    let P := w.dot (A.mulVec w)
    let L := (w.cross (A.mulVec w)).normSq
    let D := (2 * A.frobSq - W) * W^2 - 3 * P^2 - 4 * L
    let z := A.twiceStrain.mulVec x
    (W * x.dot z + P * x.normSq)^2 + W * (-((w.cross x).dot z))^2 = x.normSq^2 * D := by
  intro w W P L D z
  let B := A.twiceStrain
  let v := B.mulVec w
  let c := 2 * A.frobSq - W
  have hp : W * z.normSq + x.normSq * v.normSq - c * W * x.normSq +
      w.dot v * x.dot z - (w.dot z)^2 = 0 := by
    obtain ⟨a, b, f, g, k, eB, ec⟩ := strain_parameters A h
    have he := strain_plane a b f g k w x
    change w.dot x = 0 at hx
    change c = _ at ec
    dsimp only at he
    rw [hx, Semiring.zero_mul, ← eB, ← ec] at he
    exact he
  have hm : w.dot v = 2 * P ∧ (w.cross v).normSq = 4 * L := curl_moments A
  have hv := hm.2
  rw [lagrange_cross, hm.1] at hv
  rw [hm.1] at hp
  have hg := gram_volume w x z
  change w.dot x = 0 at hx
  rw [hx] at hg
  change _ = x.normSq^2 * (c * W^2 - 3 * P^2 - 4 * L)
  unfold W at *
  grind

-- Separate the skew part of Au, then remove the axial component of u.
private theorem lamb_shear (A : Mat3 R) (u : Vec3 R) :
    let w := A.curl
    let x := w.cross u
    let W := w.normSq
    2 * W * x.dot (A.mulVec u) - W * x.normSq - 2 * w.dot u * x.dot (A.mulVec w) =
      -((w.cross x).dot (A.twiceStrain.mulVec x)) := by
  have skew (x : Vec3 R) : 2 * x.dot (A.mulVec u) =
      x.dot (A.twiceStrain.mulVec u) + x.dot (A.curl.cross u) := by
    simp only [Mat3.mulVec, Mat3.twiceStrain, Mat3.curl, Vec3.dot, Vec3.cross]
    grind
  have axial (x : Vec3 R) : x.dot (A.twiceStrain.mulVec A.curl) =
      2 * x.dot (A.mulVec A.curl) := by
    rw [strain_curl]
    simp only [Vec3.dot]
    grind
  have triple (w x : Vec3 R) :
      (w.cross (w.cross u)).dot (A.twiceStrain.mulVec x) =
        w.dot u * x.dot (A.twiceStrain.mulVec w) -
        w.normSq * x.dot (A.twiceStrain.mulVec u) := by
    simp only [Mat3.mulVec, Mat3.twiceStrain, Vec3.normSq, Vec3.dot, Vec3.cross]
    grind
  intro w x W
  have hs : 2 * x.dot (A.mulVec u) = x.dot (A.twiceStrain.mulVec u) + x.normSq := skew x
  have ht : (w.cross x).dot (A.twiceStrain.mulVec x) =
      w.dot u * x.dot (A.twiceStrain.mulVec A.curl) - W * x.dot (A.twiceStrain.mulVec u) :=
    triple w x
  rw [axial] at ht
  change (w.cross x).dot _ = w.dot u * (2 * x.dot (A.mulVec w)) - W * _ at ht
  grind

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

private theorem lamb_projection (W X D J F a b : R) (hw : 0 ≤ W)
    (hz : W = 0 → J = 0 ∧ F = 0) (he : J^2 + W * F^2 = X^2 * D) :
    let T := (a * J + b * W * F)^2
    let U := (a^2 + W * b^2) * X^2 * D
    T ≤ U ∧ (T = U ↔ a * F = b * J) ∧ T + W * (a * F - b * J)^2 = U := by
  intro T U
  have gap : T + W * (a * F - b * J)^2 = U := by
    unfold T U
    rw [Semiring.mul_assoc _ (X^2), ← he]
    grind
  have hn : 0 ≤ W * (a * F - b * J)^2 := OrderedRing.mul_nonneg hw OrderedRing.sq_nonneg
  refine ⟨by grind, ⟨?_, ?_⟩, gap⟩
  · intro e
    rcases PartialOrder.le_iff_lt_or_eq.mp hw with hp | h0
    · by_cases hf : a * F - b * J = 0
      · grind
      have := OrderedRing.mul_pos hp (OrderedRing.sq_pos hf)
      grind
    · obtain ⟨hj, hf⟩ := hz h0.symm
      rw [hj, hf, Semiring.mul_zero, Semiring.mul_zero]
  · intro e
    rw [e] at gap
    grind

/-- Sharp support bound for the Lamb vector x = curl A × u at fixed speed
    and helicity H. J is its centered strain and F measures the component
    of convective acceleration along x after skew and axial corrections.
    The pair lies on an exact ellipse. Every linear projection has a square
    remainder, with an equality criterion valid also for vanishing curl. -/
theorem ns3d_lamb_helicity_sharp (A : Mat3 R) (h : A.trace = 0) (u : Vec3 R) (a b : R) :
    let w := A.curl
    let W := w.normSq
    let H := w.dot u
    let x := w.cross u
    let X := x.normSq
    let P := w.dot (A.mulVec w)
    let L := (w.cross (A.mulVec w)).normSq
    let D := (2 * A.frobSq - W) * W^2 - 3 * P^2 - 4 * L
    let J := W * x.dot (A.twiceStrain.mulVec x) + P * X
    let F := 2 * W * x.dot (A.mulVec u) - W * X - 2 * H * x.dot (A.mulVec w)
    let T := (a * J + b * W * F)^2
    let U := (a^2 + W * b^2) * X^2 * D
    0 ≤ D ∧ X = W * u.normSq - H^2 ∧
    F = -((w.cross x).dot (A.twiceStrain.mulVec x)) ∧
    J^2 + W * F^2 = X^2 * D ∧
    T ≤ U ∧ (T = U ↔ a * F = b * J) ∧ T + W * (a * F - b * J)^2 = U := by
  intro w W H x X P L D J F T U
  have hf : F = -((w.cross x).dot (A.twiceStrain.mulVec x)) := lamb_shear A u
  have hx : w.dot x = 0 := by
    simp only [x, Vec3.dot, Vec3.cross]
    grind
  have he : J^2 + W * F^2 = X^2 * D := by
    rw [hf]
    exact strain_plane_gap A h x hx
  have hd : 0 ≤ D := (ns3d_cubic_strain_stretching_sharp A h).1
  refine ⟨hd, lagrange_cross w u, hf, he, lamb_projection W X D J F a b (normSq_nonneg w) ?_ he⟩
  intro hw
  have h0 : w = ⟨0, 0, 0⟩ := normSq_zero hw
  rw [hf]
  unfold J P
  rw [hw, h0]
  simp only [Vec3.cross, Vec3.dot, Semiring.zero_mul, Semiring.add_zero]
  grind

end LambVector

-- A transverse basis e, w × e need not be normalized in both directions.
-- Its squared lengths 1 and W keep the change of coordinates polynomial.
section LambFrame
open Lean.Grind
variable {R : Type} [CommRing R]

private def planeVec (a b : R) (e y : Vec3 R) : Vec3 R :=
  ⟨a * e.x + b * y.x, a * e.y + b * y.y, a * e.z + b * y.z⟩

private theorem lamb_rotation (A : Mat3 R) (h : A.trace = 0)
    (e : Vec3 R) (ho : A.curl.dot e = 0) (he : e.normSq = 1) (a b : R) :
    let w := A.curl
    let W := w.normSq
    let P := w.dot (A.mulVec w)
    let B := A.twiceStrain
    let y := w.cross e
    let x := planeVec a b e y
    let j := W * e.dot (B.mulVec e) + P
    let f := -(y.dot (B.mulVec e))
    w.dot x = 0 ∧ x.normSq = a^2 + W * b^2 ∧
    W * x.dot (B.mulVec x) + P * x.normSq = (a^2 - W * b^2) * j - 2 * W * a * b * f ∧
    -((w.cross x).dot (B.mulVec x)) = (a^2 - W * b^2) * f + 2 * a * b * j := by
  intro w W P B y x j f
  change w.dot e = 0 at ho
  have hn : x.normSq = a^2 + W * b^2 := by
    have eq (v : Vec3 R) : (planeVec a b e (v.cross e)).normSq =
        a^2 * e.normSq + b^2 * (v.cross e).normSq := by
      simp only [planeVec, Vec3.cross, Vec3.normSq, Vec3.dot]
      grind
    unfold x y
    rw [eq, lagrange_cross, ho, he]
    unfold W
    grind
  have hy : y.dot (B.mulVec y) = -(W * e.dot (B.mulVec e)) - 2 * P := by
    have eq (v : Vec3 R) : (v.cross e).dot (B.mulVec (v.cross e)) =
        2 * A.trace * (v.cross e).normSq - v.normSq * e.dot (B.mulVec e) -
        e.normSq * v.dot (B.mulVec v) + 2 * v.dot e * v.dot (B.mulVec e) := by
      simp only [B, Mat3.trace, Mat3.twiceStrain, Mat3.mulVec, Vec3.dot, Vec3.normSq, Vec3.cross]
      grind
    have hp : w.dot (B.mulVec w) = 2 * P := (curl_moments A).1
    unfold y W
    rw [eq, ho, he, hp, h]
    grind
  have hc : w.cross x = planeVec (-(W * b)) a e y := by
    simp only [x, y, planeVec, W, Vec3.cross, Vec3.dot, Vec3.normSq, Vec3.mk.injEq] at ho ⊢
    grind
  have form (s t : R) :
      (planeVec s t e y).dot (B.mulVec x) = s * a * e.dot (B.mulVec e) +
      (s * b + t * a) * y.dot (B.mulVec e) + t * b * y.dot (B.mulVec y) := by
    simp only [x, B, Mat3.mulVec, Mat3.twiceStrain, Vec3.dot, planeVec]
    grind
  refine ⟨?_, hn, ?_, ?_⟩
  · simp only [x, y, planeVec, Vec3.cross, Vec3.dot] at ho ⊢
    grind
  · have eq := form a b
    rw [hy] at eq
    change x.dot (B.mulVec x) = _ at eq
    rw [eq, hn]
    unfold j f
    grind
  · rw [hc, form, hy]
    unfold j f
    grind

end LambFrame

section LambAttainment
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

-- Every point of the weighted circle has a half-angle. The sign choice
-- handles either vanishing coordinate without dividing by it.
private theorem lamb_half_angle (root : ∀ t : R, 0 ≤ t → ∃ r : R, r^2 = t)
    (W X m n : R) (hw : 0 < W) (hx : 0 ≤ X) (he : m^2 + W * n^2 = X^2) :
    ∃ a b : R, a^2 + W * b^2 = X ∧ a^2 - W * b^2 = m ∧ 2 * a * b = n := by
  have scaled (k t : R) (hk : 0 < k) (ht : 0 ≤ t) : ∃ z : R, k * z^2 = t := by
    obtain ⟨s, hs⟩ := solve_scale hk t
    have h : 0 ≤ s := by
      apply LinearOrder.le_of_not_lt
      intro hn
      have := OrderedRing.mul_neg_of_pos_of_neg hk hn
      grind
    obtain ⟨z, hz⟩ := root s h
    exact ⟨z, by rw [hz, hs]⟩
  have hn : 0 ≤ W * n^2 := OrderedRing.mul_nonneg (Std.le_of_lt hw) OrderedRing.sq_nonneg
  have hp : 0 ≤ X + m := by
    apply LinearOrder.le_of_not_lt
    intro h
    have := OrderedRing.mul_neg_of_pos_of_neg (show 0 < X - m by grind) h
    grind
  have hm : 0 ≤ X - m := by
    apply LinearOrder.le_of_not_lt
    intro h
    have := OrderedRing.mul_neg_of_pos_of_neg (show 0 < X + m by grind) h
    grind
  obtain ⟨a, ha⟩ := scaled 2 _ (by grind) hp
  obtain ⟨b, hb⟩ := scaled (2 * W) _ (by grind) hm
  have e : (2 * a * b - n) * (2 * a * b + n) = 0 := by
    apply cancel_pos hw
    rw [show W * ((2 * a * b - n) * (2 * a * b + n)) =
        2 * a^2 * (2 * W * b^2) - W * n^2 by grind, ha, hb]
    grind
  by_cases h : 2 * a * b - n = 0
  · exact ⟨a, b, by grind, by grind, by grind⟩
  have := cancel_ne h e
  exact ⟨a, -b, by grind, by grind, by grind⟩

-- Invert the map (m,n) ↦ (m j − W n f, m f + n j). Its squared
-- length in the weighted metric is multiplied by j² + W f².
private theorem lamb_coordinates (W q j f J F : R) (hp : 0 < j^2 + W * f^2)
    (he : J^2 + W * F^2 = q * (j^2 + W * f^2)) :
    ∃ m n : R, m^2 + W * n^2 = q ∧ m * j - W * n * f = J ∧ m * f + n * j = F := by
  let D := j^2 + W * f^2
  change 0 < D at hp
  obtain ⟨m, hm⟩ := solve_scale hp (J * j + W * F * f)
  obtain ⟨n, hn⟩ := solve_scale hp (F * j - J * f)
  have ej : m * j - W * n * f = J := by
    have e : D * (m * j - W * n * f - J) = 0 := by
      rw [show D * (m * j - W * n * f - J) = D * m * j - W * (D * n) * f - D * J by grind,
          hm, hn]
      unfold D
      grind
    have := cancel_pos hp e
    grind
  have ef : m * f + n * j = F := by
    have e : D * (m * f + n * j - F) = 0 := by
      rw [show D * (m * f + n * j - F) = D * m * f + D * n * j - D * F by grind, hm, hn]
      unfold D
      grind
    have := cancel_pos hp e
    grind
  refine ⟨m, n, ?_, ej, ef⟩
  rw [← ej, ← ef] at he
  have e : D * (m^2 + W * n^2 - q) = 0 := by
    unfold D
    grind
  have := cancel_pos hp e
  grind

-- Rotate (j,f) to (J,F) by squaring (a,b) in the transverse plane.
private theorem lamb_phase (root : ∀ t : R, 0 ≤ t → ∃ r : R, r^2 = t)
    (W X j f J F : R) (hw : 0 < W) (hx : 0 ≤ X)
    (he : J^2 + W * F^2 = X^2 * (j^2 + W * f^2)) :
    ∃ a b : R, a^2 + W * b^2 = X ∧
      (a^2 - W * b^2) * j - 2 * W * a * b * f = J ∧
      (a^2 - W * b^2) * f + 2 * a * b * j = F := by
  let D := j^2 + W * f^2
  have hz (s t : R) (h : s^2 + W * t^2 = 0) : s = 0 ∧ t = 0 := by
    have h₁ : 0 ≤ s^2 := OrderedRing.sq_nonneg
    have h₂ : 0 ≤ W * t^2 := OrderedRing.mul_nonneg (Std.le_of_lt hw) OrderedRing.sq_nonneg
    by_cases hs : s = 0
    · by_cases ht : t = 0
      · exact ⟨hs, ht⟩
      have := OrderedRing.mul_pos hw (OrderedRing.sq_pos ht)
      grind
    have := OrderedRing.sq_pos hs
    grind
  by_cases hd : D = 0
  · obtain ⟨hj, hf⟩ := hz j f hd
    obtain ⟨hJ, hF⟩ := hz J F (by rw [he, hj, hf]; grind)
    obtain ⟨a, ha⟩ := root X hx
    exact ⟨a, 0, by grind, by grind, by grind⟩
  have hp : 0 < D := by
    have h₁ : 0 ≤ j^2 := OrderedRing.sq_nonneg
    have h₂ : 0 ≤ W * f^2 := OrderedRing.mul_nonneg (Std.le_of_lt hw) OrderedRing.sq_nonneg
    unfold D at hd ⊢
    grind
  obtain ⟨m, n, h, ej, ef⟩ := lamb_coordinates W (X^2) j f J F hp he
  obtain ⟨a, b, ha, hb, hc⟩ := lamb_half_angle root W X m n hw hx h
  rw [← hb, ← hc] at ej ef
  exact ⟨a, b, ha, by grind, by grind⟩

private theorem transverse_unit (root : ∀ t : R, 0 ≤ t → ∃ r : R, r^2 = t)
    (w : Vec3 R) : ∃ e : Vec3 R, w.dot e = 0 ∧ e.normSq = 1 := by
  let v : Vec3 R := ⟨-w.y, w.x, 0⟩
  rcases PartialOrder.le_iff_lt_or_eq.mp (normSq_nonneg v) with hp | hz
  · obtain ⟨r, hr⟩ := root v.normSq (Std.le_of_lt hp)
    have hn : r ≠ 0 := by
      intro he
      rw [he] at hr
      grind
    have hs : (r⁻¹)^2 * v.normSq = 1 := by
      rw [← hr, show (r⁻¹)^2 * r^2 = (r * r⁻¹)^2 by grind, Field.mul_inv_cancel hn]
      grind
    refine ⟨⟨r⁻¹ * v.x, r⁻¹ * v.y, 0⟩, ?_, ?_⟩
    · simp only [v, Vec3.dot]
      grind
    · simp only [v, Vec3.normSq, Vec3.dot] at hs ⊢
      grind
  · have he := normSq_zero hz.symm
    refine ⟨⟨1, 0, 0⟩, ?_, ?_⟩
    · simp only [v, Vec3.mk.injEq, Vec3.dot] at he ⊢
      grind
    · simp only [Vec3.normSq, Vec3.dot]
      grind

-- Invert u ↦ (w · u, w × u). Lagrange's identity then fixes the speed.
private theorem velocity_of_lamb (w x : Vec3 R) (U H : R) (hw : 0 < w.normSq)
    (ho : w.dot x = 0) (hx : x.normSq = w.normSq * U - H^2) :
    ∃ u : Vec3 R, u.normSq = U ∧ w.dot u = H ∧ w.cross u = x := by
  obtain ⟨s, hs⟩ := solve_scale hw 1
  let u := planeVec (s * H) (-s) w (w.cross x)
  have hh : w.dot u = H := by
    simp only [u, planeVec, Vec3.cross, Vec3.normSq, Vec3.dot] at hs ⊢
    grind
  have hc : w.cross u = x := by
    have e : w.cross u = planeVec (w.normSq * s) (-(w.dot x * s)) x w := by
      simp only [u, planeVec, Vec3.cross, Vec3.normSq, Vec3.dot, Vec3.mk.injEq]
      grind
    rw [e, hs, ho]
    rw [show x = ⟨x.x, x.y, x.z⟩ from rfl]
    simp only [planeVec, Vec3.mk.injEq]
    grind
  refine ⟨u, ?_, hh, hc⟩
  have h := lagrange_cross w u
  rw [hc, hh, hx] at h
  have := cancel_pos hw (show w.normSq * (u.normSq - U) = 0 by grind)
  grind

-- Converse with the entire gradient held fixed. No eigendirections or
-- trigonometric functions are needed, even to reach both signs of F.
private theorem lamb_helicity_attainment (root : ∀ t : R, 0 ≤ t → ∃ r : R, r^2 = t)
    (A : Mat3 R) (h : A.trace = 0) (U H J F : R) :
    let w := A.curl
    let W := w.normSq
    let X := W * U - H^2
    let P := w.dot (A.mulVec w)
    let L := (w.cross (A.mulVec w)).normSq
    let D := (2 * A.frobSq - W) * W^2 - 3 * P^2 - 4 * L
    0 < W → 0 ≤ X → J^2 + W * F^2 = X^2 * D →
    ∃ u : Vec3 R, u.normSq = U ∧ w.dot u = H ∧
      let x := w.cross u
      x.normSq = X ∧ W * x.dot (A.twiceStrain.mulVec x) + P * x.normSq = J ∧
      2 * W * x.dot (A.mulVec u) - W * x.normSq - 2 * w.dot u * x.dot (A.mulVec w) = F := by
  intro w W X P L D hw hx htarget
  obtain ⟨e, ho, he⟩ := transverse_unit root w
  let B := A.twiceStrain
  let j := W * e.dot (B.mulVec e) + P
  let f := -((w.cross e).dot (B.mulVec e))
  have hD : j^2 + W * f^2 = D := by
    have hg : (W * e.dot (B.mulVec e) + P * e.normSq)^2 + W * f^2 = e.normSq^2 * D :=
      strain_plane_gap A h e ho
    rw [he] at hg
    unfold j
    grind
  rw [← hD] at htarget
  obtain ⟨a, b, hn, hj, hf⟩ := lamb_phase root W X j f J F hw hx htarget
  let x := planeVec a b e (w.cross e)
  obtain ⟨hperp, hnorm, hJ, hF⟩ := lamb_rotation A h e ho he a b
  have hX : x.normSq = X := hnorm.trans hn
  obtain ⟨u, hu, hh, hc⟩ := velocity_of_lamb w x U H hw hperp hX
  refine ⟨u, hu, hh, ?_⟩
  have shear : 2 * W * (w.cross u).dot (A.mulVec u) - W * (w.cross u).normSq -
      2 * w.dot u * (w.cross u).dot (A.mulVec w) =
      -((w.cross (w.cross u)).dot (B.mulVec (w.cross u))) := lamb_shear A u
  dsimp only
  rw [hc] at shear ⊢
  exact ⟨hX, hJ.trans hj, shear.trans (hF.trans hf)⟩

-- Every scalar inside the bound is attained, including both endpoints.
private theorem lamb_projection_attainment (root : ∀ t : R, 0 ≤ t → ∃ r : R, r^2 = t)
    (A : Mat3 R) (h : A.trace = 0) (U H a b t : R) :
    let w := A.curl
    let W := w.normSq
    let X := W * U - H^2
    let P := w.dot (A.mulVec w)
    let L := (w.cross (A.mulVec w)).normSq
    let D := (2 * A.frobSq - W) * W^2 - 3 * P^2 - 4 * L
    0 < W → 0 ≤ X → 0 < a^2 + W * b^2 → t^2 ≤ (a^2 + W * b^2) * X^2 * D →
    ∃ u : Vec3 R, u.normSq = U ∧ w.dot u = H ∧
      let x := w.cross u
      let J := W * x.dot (A.twiceStrain.mulVec x) + P * x.normSq
      let F := 2 * W * x.dot (A.mulVec u) - W * x.normSq - 2 * w.dot u * x.dot (A.mulVec w)
      a * J + b * W * F = t := by
  intro w W X P L D hw hx hp ht
  obtain ⟨s, hs⟩ := solve_scale hw ((a^2 + W * b^2) * X^2 * D - t^2)
  have hn : 0 ≤ s := by
    apply LinearOrder.le_of_not_lt
    intro hneg
    have := OrderedRing.mul_neg_of_pos_of_neg hw hneg
    grind
  obtain ⟨g, hg⟩ := root s hn
  have he : t^2 + W * g^2 = X^2 * D * (a^2 + W * (-b)^2) := by
    rw [hg, hs]
    grind
  obtain ⟨J, F, hJF, et, _⟩ := lamb_coordinates W (X^2 * D) a (-b) t g (by grind) he
  obtain ⟨u, hu, hh, _, hj, hf⟩ := lamb_helicity_attainment root A h U H J F hw hx hJF
  refine ⟨u, hu, hh, ?_⟩
  dsimp only
  rw [hj, hf]
  grind

end LambAttainment

-- Fix the strict V3 midpoint matrix, speed and helicity. The first pair
-- reaches both extremes of J. The second pair reaches both extremes of
-- -7 J + 12 W F with neither strain component zero.
example :
    let A : Mat3 := ⟨2, 2, 0, 2, -1, 1, 0, 3, -1⟩
    let w := A.curl
    let W := w.normSq
    let P := w.dot (A.mulVec w)
    let L := (w.cross (A.mulVec w)).normSq
    let D := (2 * A.frobSq - W) * W^2 - 3 * P^2 - 4 * L
    let data := fun (u : Vec3) =>
      let x := w.cross u
      let X := x.normSq
      let J := W * x.dot (A.twiceStrain.mulVec x) + P * X
      let F := 2 * W * x.dot (A.mulVec u) - W * X - 2 * w.dot u * x.dot (A.mulVec w)
      (u.normSq, w.dot u, X, J, F, -7 * J + 12 * W * F)
    (A.trace, W, P, L, D) = (0, 4, 8, 64, 256) ∧
    data ⟨1, 5, 5⟩ = (51, 2, 200, -3200, 0, 22400) ∧
    data ⟨1, 5, -5⟩ = (51, 2, 200, 3200, 0, -22400) ∧
    data ⟨1, 7, 1⟩ = (51, 2, 200, -896, 1536, 80000) ∧
    data ⟨1, -1, 7⟩ = (51, 2, 200, 896, -1536, -80000) := by decide

/-! ## Section 3: Exact polynomial Young's inequality (3/4, 1/4) -/

/-- Exact 4-power Young's inequality via sum-of-squares factorization:
    `3 * u^4 - 4 * u^3 * v + v^4 = (u - v)^2 * (3 * u^2 + 2 * u * v + v^2) >= 0`. -/
theorem young_34_14_int (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    4 * u ^ 3 * v ≤ 3 * u ^ 4 + v ^ 4 := by
  have hfac : 3 * u ^ 4 + v ^ 4 - 4 * u ^ 3 * v =
      (u - v) * (u - v) * (2 * u * u + (u + v) * (u + v)) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; grind
  have hsq1 : 0 ≤ (u - v) * (u - v) := by
    rcases Int.le_total v u with h | h
    · exact Int.mul_nonneg (by omega) (by omega)
    · have : (u - v) * (u - v) = (v - u) * (v - u) := by grind
      rw [this]; exact Int.mul_nonneg (by omega) (by omega)
  have hsq2 : 0 ≤ 2 * u * u + (u + v) * (u + v) :=
    Int.add_nonneg
      (Int.mul_nonneg (Int.mul_nonneg (by decide) hu) hu)
      (Int.mul_nonneg (by omega) (by omega))
  have hprod : 0 ≤ (u - v) * (u - v) * (2 * u * u + (u + v) * (u + v)) :=
    Int.mul_nonneg hsq1 hsq2
  omega

/-! ## Section 4: Ordered-field + derivative + exp model for 3D NS ODE barriers -/

/-- Minimal ordered-field + derivative + `exp` interface (a structure parameter,
    NOT a Lean `axiom`, so `#print axioms` stays strictly standard). -/
structure RealCalcModel (α : Type) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  neg : α → α
  inv : α → α
  lt : α → α → Prop
  le : α → α → Prop
  exp : α → α

  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ a b c, lt a b → le b c → lt a c
  lt_of_le_of_lt : ∀ a b c, le a b → lt b c → lt a c
  le_of_lt : ∀ a b, lt a b → le a b
  lt_or_eq_of_le : ∀ a b, le a b → lt a b ∨ a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_lt_add_left : ∀ a b c, lt b c → lt (add a b) (add a c)
  add_le_add_left : ∀ a b c, le b c → le (add a b) (add a c)
  mul_lt_mul_of_pos_left : ∀ a b c, lt zero a → lt b c → lt (mul a b) (mul a c)
  mul_le_mul_of_nonneg_left : ∀ a b c, le zero a → le b c → le (mul a b) (mul a c)

  exp_zero : exp zero = one
  exp_add : ∀ x y, exp (add x y) = mul (exp x) (exp y)
  exp_pos : ∀ x, lt zero (exp x)

  -- Faithful real derivative relation `HasDeriv f f' t` (inhabited by `HasDerivAt` on ℝ).
  HasDeriv : (α → α) → (α → α) → α → Prop
  hasDeriv_const : ∀ c t, HasDeriv (fun _ => c) (fun _ => zero) t
  hasDeriv_id : ∀ t, HasDeriv (fun x => x) (fun _ => one) t
  hasDeriv_neg : ∀ f f' t, HasDeriv f f' t → HasDeriv (fun x => neg (f x)) (fun x => neg (f' x)) t
  hasDeriv_add : ∀ f f' g g' t, HasDeriv f f' t → HasDeriv g g' t →
    HasDeriv (fun x => add (f x) (g x)) (fun x => add (f' x) (g' x)) t
  hasDeriv_mul : ∀ f f' g g' t, HasDeriv f f' t → HasDeriv g g' t →
    HasDeriv (fun x => mul (f x) (g x)) (fun x => add (mul (f' x) (g x)) (mul (f x) (g' x))) t
  hasDeriv_inv : ∀ f f' t, f t ≠ zero → HasDeriv f f' t →
    HasDeriv (fun x => inv (f x)) (fun x => neg (mul (f' x) (inv (mul (f x) (f x))))) t
  hasDeriv_exp_comp : ∀ f f' t, HasDeriv f f' t →
    HasDeriv (fun x => exp (f x)) (fun x => mul (f' x) (exp (f x))) t

  -- Mean-value monotonicity rule: requires genuine `HasDeriv f f' t` on `[0, T]`.
  noninc_of_deriv_nonpos :
    ∀ (f f' : α → α) (T : α),
      le zero T →
      (∀ t, le zero t → le t T → HasDeriv f f' t) →
      (∀ t, le zero t → le t T → le (f' t) zero) →
      le (f T) (f zero)

section FieldCore

variable {α : Type} (M : RealCalcModel α)

local infixl:65 " +ₘ " => M.add
local infixl:70 " *ₘ " => M.mul
local infix:50 " <ₘ " => M.lt
local infix:50 " ≤ₘ " => M.le
local notation "Zₘ" => M.zero
local notation "Iₘ" => M.one

def subM (a b : α) : α := M.add a (M.neg b)
def divM (a b : α) : α := M.mul a (M.inv b)
def powM (x : α) : Nat → α
  | 0 => M.one
  | n + 1 => M.mul (powM x n) x
def ofNatM : Nat → α
  | 0 => M.zero
  | n + 1 => M.add (ofNatM n) M.one

private theorem zero_addM (a : α) : (Zₘ +ₘ a) = a := by
  rw [M.add_comm, M.add_zero]

private theorem neg_addM (a : α) : (M.neg a +ₘ a) = Zₘ := by
  rw [M.add_comm, M.add_neg]

private theorem one_mulM (a : α) : (Iₘ *ₘ a) = a := by
  rw [M.mul_comm, M.mul_one]

private theorem inv_mulM {a : α} (ha : a ≠ Zₘ) : (M.inv a *ₘ a) = Iₘ := by
  rw [M.mul_comm, M.mul_inv a ha]

private theorem add_mulM (a b c : α) : ((a +ₘ b) *ₘ c) = ((a *ₘ c) +ₘ (b *ₘ c)) := by
  rw [M.mul_comm, M.mul_add, M.mul_comm c a, M.mul_comm c b]

private theorem mul_zeroM (a : α) : (a *ₘ Zₘ) = Zₘ := by
  have h : (a *ₘ Zₘ) +ₘ (a *ₘ Zₘ) = (a *ₘ Zₘ) +ₘ Zₘ := by
    rw [← M.mul_add, M.add_zero, M.add_zero]
  have h2 := congrArg (fun x => M.add (M.neg (a *ₘ Zₘ)) x) h
  simpa [← M.add_assoc, neg_addM M, zero_addM M, M.add_zero] using h2

private theorem zero_mulM (a : α) : (Zₘ *ₘ a) = Zₘ := by
  rw [M.mul_comm, mul_zeroM M]

private theorem neg_mul_eqM (a b : α) : (M.neg a *ₘ b) = M.neg (a *ₘ b) := by
  have e : (a *ₘ b) +ₘ (M.neg a *ₘ b) = Zₘ := by
    rw [← add_mulM M, M.add_neg, zero_mulM M]
  have e2 := congrArg (fun x => M.add (M.neg (a *ₘ b)) x) e
  simpa [← M.add_assoc, neg_addM M, zero_addM M, M.add_zero] using e2

private theorem mul_neg_eqM (a b : α) : (a *ₘ M.neg b) = M.neg (a *ₘ b) := by
  rw [M.mul_comm a (M.neg b), neg_mul_eqM M, M.mul_comm b a]

private theorem ne_zero_of_posM {a : α} (h : Zₘ <ₘ a) : a ≠ Zₘ := by
  intro heq; subst heq; exact M.lt_irrefl _ h

private theorem zero_lt_oneM : Zₘ <ₘ Iₘ := by
  rcases M.le_total Zₘ Iₘ with h | h
  · rcases M.lt_or_eq_of_le _ _ h with hlt | heq
    · exact hlt
    · exact False.elim (M.zero_ne_one heq)
  · rcases M.lt_or_eq_of_le _ _ h with hlt | heq
    · have hneg_pos : Zₘ <ₘ M.neg Iₘ := by
        have h2 : (Iₘ +ₘ M.neg Iₘ) <ₘ (Zₘ +ₘ M.neg Iₘ) := by
          rw [M.add_comm Iₘ, M.add_comm Zₘ]
          exact M.add_lt_add_left _ _ _ hlt
        rw [M.add_neg, zero_addM M] at h2
        exact h2
      have hsq : (M.neg Iₘ *ₘ Zₘ) <ₘ (M.neg Iₘ *ₘ M.neg Iₘ) :=
        M.mul_lt_mul_of_pos_left _ _ _ hneg_pos hneg_pos
      rw [mul_zeroM M] at hsq
      have hnsq : (M.neg Iₘ *ₘ M.neg Iₘ) = Iₘ := by
        have e1 : ((Iₘ +ₘ M.neg Iₘ) *ₘ M.neg Iₘ) = Zₘ := by
          rw [M.add_neg, zero_mulM M]
        rw [add_mulM M, one_mulM M] at e1
        have e2 := congrArg (fun x => M.add Iₘ x) e1
        rw [← M.add_assoc, M.add_neg, zero_addM M, M.add_zero] at e2
        exact e2
      rw [hnsq] at hsq
      exact False.elim (M.lt_irrefl _ (M.lt_trans _ _ _ hsq hlt))
    · exact False.elim (M.zero_ne_one heq.symm)

private theorem add_le_add_rightM {a b c : α} (h : a ≤ₘ b) : (a +ₘ c) ≤ₘ (b +ₘ c) := by
  rw [M.add_comm a c, M.add_comm b c]
  exact M.add_le_add_left c a b h

private theorem add_le_addM {a b c d : α} (h1 : a ≤ₘ b) (h2 : c ≤ₘ d) :
    (a +ₘ c) ≤ₘ (b +ₘ d) :=
  M.le_trans _ _ _ (add_le_add_rightM M h1) (M.add_le_add_left b c d h2)

private theorem mul_le_mul_of_nonneg_rightM {a b c : α} (hc : Zₘ ≤ₘ c) (h : a ≤ₘ b) :
    (a *ₘ c) ≤ₘ (b *ₘ c) := by
  rw [M.mul_comm a c, M.mul_comm b c]
  exact M.mul_le_mul_of_nonneg_left c a b hc h

private theorem mul_nonnegM {a b : α} (ha : Zₘ ≤ₘ a) (hb : Zₘ ≤ₘ b) : Zₘ ≤ₘ (a *ₘ b) := by
  have h := M.mul_le_mul_of_nonneg_left a Zₘ b ha hb
  rwa [mul_zeroM M] at h

private theorem mul_le_mul_nonnegM {a b c d : α}
    (ha : Zₘ ≤ₘ a) (hd : Zₘ ≤ₘ d) (h1 : a ≤ₘ c) (h2 : b ≤ₘ d) :
    (a *ₘ b) ≤ₘ (c *ₘ d) := by
  exact M.le_trans _ _ _ (M.mul_le_mul_of_nonneg_left a b d ha h2)
    (mul_le_mul_of_nonneg_rightM M hd h1)

private theorem ofNatM_pos {n : Nat} (hn : 0 < n) : Zₘ <ₘ ofNatM M n := by
  induction n with
  | zero => cases hn
  | succ n ih =>
    cases n with
    | zero => simpa [ofNatM, zero_addM M] using zero_lt_oneM M
    | succ k =>
      have hp := ih (Nat.succ_pos k)
      have h1 : (Zₘ +ₘ ofNatM M (k + 1)) <ₘ (Iₘ +ₘ ofNatM M (k + 1)) := by
        rw [M.add_comm Zₘ, M.add_comm Iₘ]
        exact M.add_lt_add_left _ _ _ (zero_lt_oneM M)
      rw [zero_addM M, M.add_comm Iₘ] at h1
      exact M.lt_trans _ _ _ hp h1

private theorem sub_nonpos_of_leM {a b : α} (h : a ≤ₘ b) : subM M a b ≤ₘ Zₘ := by
  have h1 := add_le_add_rightM M h (c := M.neg b)
  rwa [M.add_neg] at h1

private theorem le_of_sub_nonposM {a b : α} (h : subM M a b ≤ₘ Zₘ) : a ≤ₘ b := by
  have h1 := add_le_add_rightM M h (c := b)
  rw [zero_addM M] at h1
  simpa [subM, M.add_assoc, neg_addM M, M.add_zero] using h1

private theorem le_of_pow4_le_pow4 {a b : α} (_ha : Zₘ ≤ₘ a) (hb : Zₘ ≤ₘ b)
    (h : powM M a 4 ≤ₘ powM M b 4) : a ≤ₘ b := by
  rcases M.le_total a b with hab | hba
  · exact hab
  · rcases M.lt_or_eq_of_le _ _ hba with hlt | heq
    · have hb_lt : Zₘ ≤ₘ b := hb
      have h2 : (b *ₘ b) <ₘ (a *ₘ a) := by
        have h1 : (b *ₘ b) ≤ₘ (b *ₘ a) := M.mul_le_mul_of_nonneg_left b b a hb_lt (M.le_of_lt _ _ hlt)
        have ha_pos : Zₘ <ₘ a := M.lt_of_le_of_lt _ _ _ hb hlt
        have h3 : (b *ₘ a) <ₘ (a *ₘ a) := by
          rw [M.mul_comm b a, M.mul_comm a a]
          exact M.mul_lt_mul_of_pos_left a b a ha_pos hlt
        exact M.lt_of_le_of_lt _ _ _ h1 h3
      have hbb_nn : Zₘ ≤ₘ (b *ₘ b) := mul_nonnegM M hb hb
      have haa_pos : Zₘ <ₘ (a *ₘ a) := M.lt_of_le_of_lt _ _ _ hbb_nn h2
      have h4 : ((b *ₘ b) *ₘ (b *ₘ b)) <ₘ ((a *ₘ a) *ₘ (a *ₘ a)) := by
        have h1 := M.mul_le_mul_of_nonneg_left (b *ₘ b) (b *ₘ b) (a *ₘ a) hbb_nn (M.le_of_lt _ _ h2)
        have h3 : ((b *ₘ b) *ₘ (a *ₘ a)) <ₘ ((a *ₘ a) *ₘ (a *ₘ a)) := by
          rw [M.mul_comm (b *ₘ b) (a *ₘ a)]
          exact M.mul_lt_mul_of_pos_left _ _ _ haa_pos h2
        exact M.lt_of_le_of_lt _ _ _ h1 h3
      have heq_b : powM M b 4 = (b *ₘ b) *ₘ (b *ₘ b) := by
        simp only [powM, one_mulM M, M.mul_assoc]
      have heq_a : powM M a 4 = (a *ₘ a) *ₘ (a *ₘ a) := by
        simp only [powM, one_mulM M, M.mul_assoc]
      rw [heq_b, heq_a] at h
      exact False.elim (M.lt_irrefl _ (M.lt_of_lt_of_le _ _ _ h4 h))
    · rw [heq]; exact M.le_refl _

private theorem le_of_sq_le_sq {a b : α} (_ha : Zₘ ≤ₘ a) (hb : Zₘ ≤ₘ b)
    (h : (a *ₘ a) ≤ₘ (b *ₘ b)) : a ≤ₘ b := by
  rcases M.le_total a b with hab | hba
  · exact hab
  · rcases M.lt_or_eq_of_le _ _ hba with hlt | heq
    · have ha_pos : Zₘ <ₘ a := M.lt_of_le_of_lt _ _ _ hb hlt
      have h1 := M.mul_le_mul_of_nonneg_left b b a hb (M.le_of_lt _ _ hlt)
      have h2 : (b *ₘ a) <ₘ (a *ₘ a) := by
        rw [M.mul_comm b a, M.mul_comm a a]
        exact M.mul_lt_mul_of_pos_left a b a ha_pos hlt
      exact False.elim (M.lt_irrefl _ (M.lt_of_lt_of_le _ _ _ (M.lt_of_le_of_lt _ _ _ h1 h2) h))
    · rw [heq]; exact M.le_refl _

/-- **3D Small-Data Global Regularity Barrier (Leray / Ladyzhenskaya / Fujita-Kato):**
    For a smooth 3D Navier-Stokes solution with kinetic energy `E = ||u||_2^2 >= 0`,
    enstrophy `Y = ||grad u||_2^2 >= 0`, dissipation `Z = ||Delta u||_2^2 >= 0`,
    viscosity `nu > 0`, and vortex-stretching term `S >= 0`:
    - Poincare / Cauchy-Schwarz interpolation: `Y^2 <= E * Z`
    - 3D Ladyzhenskaya / Gagliardo-Nirenberg bound: `S^4 <= C4 * Y^3 * Z^3`
    If the dimensionless smallness condition holds:
      `C4 * (E * Y) <= nu^4`,
    then **`S <= nu * Z`** (vortex stretching is strictly absorbed by viscous
    dissipation!). Consequently `Y' <= 0` and `E' <= 0`, keeping `E * Y`
    nonincreasing for ALL time! -/
theorem ns3d_small_data_global_barrier (nu C4 E Y Z S : α)
    (hnu : Zₘ ≤ₘ nu) (hC4 : Zₘ ≤ₘ C4)
    (_hE : Zₘ ≤ₘ E) (hY : Zₘ ≤ₘ Y) (hZ : Zₘ ≤ₘ Z) (hS : Zₘ ≤ₘ S)
    (hCS : (Y *ₘ Y) ≤ₘ (E *ₘ Z))
    (hGN : powM M S 4 ≤ₘ (C4 *ₘ (powM M Y 3 *ₘ powM M Z 3)))
    (hsmall : (C4 *ₘ (E *ₘ Y)) ≤ₘ powM M nu 4) :
    S ≤ₘ (nu *ₘ Z) := by
  apply le_of_pow4_le_pow4 M hS (mul_nonnegM M hnu hZ)
  refine M.le_trans _ _ _ hGN ?_
  have hstep1 : (powM M Y 3 *ₘ powM M Z 3) ≤ₘ ((E *ₘ Y) *ₘ powM M Z 4) := by
    have hY2Z : (Y *ₘ Y) ≤ₘ (E *ₘ Z) := hCS
    have hrest_nn : Zₘ ≤ₘ (Y *ₘ (Z *ₘ (Z *ₘ Z))) :=
      mul_nonnegM M hY (mul_nonnegM M hZ (mul_nonnegM M hZ hZ))
    have hmul := mul_le_mul_of_nonneg_rightM M hrest_nn hY2Z
    have hL : (powM M Y 3 *ₘ powM M Z 3) = (Y *ₘ Y) *ₘ (Y *ₘ (Z *ₘ (Z *ₘ Z))) := by
      simp only [powM, one_mulM M, M.mul_assoc]
    have hR : (E *ₘ Z) *ₘ (Y *ₘ (Z *ₘ (Z *ₘ Z))) = (E *ₘ Y) *ₘ powM M Z 4 := by
      simp only [powM, one_mulM M, M.mul_assoc]
      rw [M.mul_comm Z (Y *ₘ (Z *ₘ (Z *ₘ Z))),
          M.mul_assoc Y (Z *ₘ (Z *ₘ Z)) Z,
          M.mul_comm (Z *ₘ (Z *ₘ Z)) Z]
    rw [hL]
    exact M.le_trans _ _ _ hmul (by rw [hR]; exact M.le_refl _)
  have hstep2 : (C4 *ₘ (powM M Y 3 *ₘ powM M Z 3)) ≤ₘ ((C4 *ₘ (E *ₘ Y)) *ₘ powM M Z 4) := by
    have h := M.mul_le_mul_of_nonneg_left C4 _ _ hC4 hstep1
    rwa [← M.mul_assoc C4 (E *ₘ Y) (powM M Z 4)] at h
  have hZ4_nn : Zₘ ≤ₘ powM M Z 4 := by
    simp only [powM, one_mulM M]
    exact mul_nonnegM M (mul_nonnegM M (mul_nonnegM M hZ hZ) hZ) hZ
  have hstep3 : ((C4 *ₘ (E *ₘ Y)) *ₘ powM M Z 4) ≤ₘ (powM M nu 4 *ₘ powM M Z 4) :=
    mul_le_mul_of_nonneg_rightM M hZ4_nn hsmall
  have hnuZ4' : powM M (nu *ₘ Z) 4 = powM M nu 4 *ₘ powM M Z 4 := by
    have h2 : (nu *ₘ Z) *ₘ (nu *ₘ Z) = (nu *ₘ nu) *ₘ (Z *ₘ Z) := by
      rw [M.mul_assoc nu Z (nu *ₘ Z), M.mul_comm Z (nu *ₘ Z),
          M.mul_assoc nu Z Z, ← M.mul_assoc nu nu (Z *ₘ Z)]
    have h4L : powM M (nu *ₘ Z) 4 = ((nu *ₘ Z) *ₘ (nu *ₘ Z)) *ₘ ((nu *ₘ Z) *ₘ (nu *ₘ Z)) := by
      simp only [powM, one_mulM M, M.mul_assoc]
    have h4R : powM M nu 4 *ₘ powM M Z 4 = ((nu *ₘ nu) *ₘ (nu *ₘ nu)) *ₘ ((Z *ₘ Z) *ₘ (Z *ₘ Z)) := by
      simp only [powM, one_mulM M, M.mul_assoc]
    rw [h4L, h4R, h2]
    rw [M.mul_assoc (nu *ₘ nu) (Z *ₘ Z),
        M.mul_comm (Z *ₘ Z) ((nu *ₘ nu) *ₘ (Z *ₘ Z)),
        M.mul_assoc (nu *ₘ nu) (Z *ₘ Z) (Z *ₘ Z),
        ← M.mul_assoc (nu *ₘ nu) (nu *ₘ nu)]
  refine M.le_trans _ _ _ hstep2 (M.le_trans _ _ _ hstep3 ?_)
  rw [← hnuZ4']; exact M.le_refl _

/-- **Exact 3D Enstrophy Dissipation Inequality (polynomial form):**
    From exact 4-power Young's inequality (`4 * u^3 * v <= 3 * u^4 + v^4`)
    applied to the 3D Ladyzhenskaya / Gagliardo-Nirenberg bound
    `S^4 <= C4 * Y^3 * Z^3`, dividing by `4` yields
      `4 * S <= 3 * nu * Z + (C4 / nu^3) * Y^3`
    (equivalently, choosing `u = (nu * Z)^(1/4)` and `v = (C4 * Y^3)^(1/4) / nu^(3/4)`
    in `S <= u^3 * v`). Stated in pure polynomial form with zero fractional powers:
      if `u^3 * v = S`, `u^4 = nu * Z`, and `v^4 * nu^3 = C4 * Y^3`, then
      `4 * S * nu^3 <= 3 * nu^4 * Z + C4 * Y^3`. -/
theorem ns3d_enstrophy_dissipation_ineq (nu C4 Y Z S u v : α)
    (hnu : Zₘ ≤ₘ nu) (hu : Zₘ ≤ₘ u) (_hv : Zₘ ≤ₘ v)
    (hS : S = powM M u 3 *ₘ v)
    (hu4 : powM M u 4 = nu *ₘ Z)
    (hv4 : (powM M v 4 *ₘ powM M nu 3) = (C4 *ₘ powM M Y 3)) :
    (ofNatM M 4 *ₘ (S *ₘ powM M nu 3)) ≤ₘ
      ((ofNatM M 3 *ₘ (powM M nu 4 *ₘ Z)) +ₘ (C4 *ₘ powM M Y 3)) := by
  have hyoung : (ofNatM M 4 *ₘ (powM M u 3 *ₘ v)) ≤ₘ
      ((ofNatM M 3 *ₘ powM M u 4) +ₘ powM M v 4) := by
    have hnn : ∀ x : α, M.neg (M.neg x) = x := by
      intro x
      have e := congrArg (fun y => M.add x y) (M.add_neg (M.neg x))
      rw [← M.add_assoc, M.add_neg, zero_addM M, M.add_zero] at e
      exact e
    have hneg_add : ∀ x y : α, M.neg (x +ₘ y) = (M.neg x +ₘ M.neg y) := by
      intro x y
      have e : (x +ₘ y) +ₘ (M.neg x +ₘ M.neg y) = Zₘ := by
        rw [M.add_assoc x y, M.add_comm (M.neg x) (M.neg y),
            ← M.add_assoc y (M.neg y) (M.neg x), M.add_neg, zero_addM M, M.add_neg]
      have e2 := congrArg (fun z => M.add (M.neg (x +ₘ y)) z) e
      rw [← M.add_assoc, neg_addM M, zero_addM M, M.add_zero] at e2
      exact e2.symm
    have hsq_sub : ∀ a b : α, Zₘ ≤ₘ (subM M a b *ₘ subM M a b) := by
      intro a b
      rcases M.le_total b a with h | h
      · have hd : Zₘ ≤ₘ subM M a b := by
          have := M.add_le_add_left (M.neg b) b a h
          rwa [neg_addM M, M.add_comm (M.neg b)] at this
        exact mul_nonnegM M hd hd
      · have hd : Zₘ ≤ₘ subM M b a := by
          have := M.add_le_add_left (M.neg a) a b h
          rwa [neg_addM M, M.add_comm (M.neg a)] at this
        have hneg : subM M a b = M.neg (subM M b a) := by
          dsimp [subM]; rw [hneg_add, hnn, M.add_comm]
        rw [hneg, neg_mul_eqM M, mul_neg_eqM M, hnn]
        exact mul_nonnegM M hd hd
    have hamgm : ∀ a b : α, ((a *ₘ b) +ₘ (a *ₘ b)) ≤ₘ ((a *ₘ a) +ₘ (b *ₘ b)) := by
      intro a b
      have hs := hsq_sub a b
      have hadd : ((subM M a b *ₘ subM M a b) +ₘ ((a *ₘ b) +ₘ (a *ₘ b))) = ((a *ₘ a) +ₘ (b *ₘ b)) := by
        dsimp [subM]
        rw [M.mul_add, add_mulM M, add_mulM M,
            mul_neg_eqM M, neg_mul_eqM M, mul_neg_eqM M, neg_mul_eqM M, hnn,
            M.mul_comm b a]
        have hcancel : ∀ x y z : α,
            ((x +ₘ M.neg y) +ₘ (M.neg y +ₘ z)) +ₘ (y +ₘ y) = (x +ₘ z) := by
          intro x y z
          rw [M.add_assoc (x +ₘ M.neg y),
              M.add_comm (M.neg y) z,
              M.add_assoc x (M.neg y)]
          congr 1
          rw [← M.add_assoc (z +ₘ M.neg y) y y,
              M.add_assoc z (M.neg y) y,
              neg_addM M, M.add_zero,
              M.add_comm z y,
              ← M.add_assoc (M.neg y) y z,
              neg_addM M, zero_addM M]
        exact hcancel (a *ₘ a) (a *ₘ b) (b *ₘ b)
      have h1 := add_le_add_rightM M hs (c := (a *ₘ b) +ₘ (a *ₘ b))
      rwa [zero_addM M, hadd] at h1
    -- (1) 2*u*v <= u^2 + v^2
    have h2uv : ((u *ₘ v) +ₘ (u *ₘ v)) ≤ₘ ((u *ₘ u) +ₘ (v *ₘ v)) := hamgm u v
    -- (2) Multiply by 2 * u^2 >= 0: 4*u^3*v <= 2*u^4 + 2*u^2*v^2
    have hstepA : (ofNatM M 4 *ₘ (powM M u 3 *ₘ v)) ≤ₘ
        ((ofNatM M 2 *ₘ powM M u 4) +ₘ (ofNatM M 2 *ₘ ((u *ₘ u) *ₘ (v *ₘ v)))) := by
      have h2u2_nn : Zₘ ≤ₘ (ofNatM M 2 *ₘ (u *ₘ u)) :=
        mul_nonnegM M (M.le_of_lt _ _ (ofNatM_pos M (by decide))) (mul_nonnegM M hu hu)
      have hm := M.mul_le_mul_of_nonneg_left _ _ _ h2u2_nn h2uv
      have h4_eq : ∀ x : α, (ofNatM M 4 *ₘ x) = (ofNatM M 2 *ₘ (x +ₘ x)) := by
        intro x; dsimp [ofNatM]; rw [zero_addM M]
        simp only [add_mulM M, one_mulM M, M.add_assoc]
      rw [h4_eq]
      have hL : (ofNatM M 2 *ₘ (u *ₘ u)) *ₘ ((u *ₘ v) +ₘ (u *ₘ v)) =
          (ofNatM M 2 *ₘ ((powM M u 3 *ₘ v) +ₘ (powM M u 3 *ₘ v))) := by
        rw [M.mul_assoc (ofNatM M 2)]
        congr 1
        rw [M.mul_add]
        simp only [powM, one_mulM M, M.mul_assoc]
      have hR : (ofNatM M 2 *ₘ (u *ₘ u)) *ₘ ((u *ₘ u) +ₘ (v *ₘ v)) =
          ((ofNatM M 2 *ₘ powM M u 4) +ₘ (ofNatM M 2 *ₘ ((u *ₘ u) *ₘ (v *ₘ v)))) := by
        rw [M.mul_add, M.mul_assoc, M.mul_assoc]
        congr 1
        · congr 1; simp only [powM, one_mulM M, M.mul_assoc]
        · exact M.mul_assoc (ofNatM M 2) (u *ₘ u) (v *ₘ v)
      rw [hL, hR] at hm
      exact hm
    -- (3) Apply AM-GM to (u^2, v^2): 2*u^2*v^2 <= u^4 + v^4
    have hstepB : (ofNatM M 2 *ₘ ((u *ₘ u) *ₘ (v *ₘ v))) ≤ₘ (powM M u 4 +ₘ powM M v 4) := by
      have h2_eq : ∀ x : α, (ofNatM M 2 *ₘ x) = (x +ₘ x) := by
        intro x; dsimp [ofNatM]; rw [zero_addM M, add_mulM M, one_mulM M]
      rw [h2_eq]
      have := hamgm (u *ₘ u) (v *ₘ v)
      simpa only [powM, one_mulM M, M.mul_assoc] using this
    have hfin := M.le_trans _ _ _ hstepA (M.add_le_add_left (ofNatM M 2 *ₘ powM M u 4) _ _ hstepB)
    have h3_eq : ((ofNatM M 2 *ₘ powM M u 4) +ₘ (powM M u 4 +ₘ powM M v 4)) =
        ((ofNatM M 3 *ₘ powM M u 4) +ₘ powM M v 4) := by
      rw [← M.add_assoc]
      congr 1
      dsimp [ofNatM]; rw [zero_addM M]
      simp only [add_mulM M, one_mulM M, M.add_assoc]
    rwa [h3_eq] at hfin
  have hnu3_nn : Zₘ ≤ₘ powM M nu 3 := by
    simp only [powM, one_mulM M]
    exact mul_nonnegM M (mul_nonnegM M hnu hnu) hnu
  have hm := mul_le_mul_of_nonneg_rightM M hnu3_nn hyoung
  rw [← hS, M.mul_assoc (ofNatM M 4) S (powM M nu 3)] at hm
  rw [add_mulM M, hv4, hu4] at hm
  have h3_eq : ((ofNatM M 3 *ₘ (nu *ₘ Z)) *ₘ powM M nu 3) =
      (ofNatM M 3 *ₘ (powM M nu 4 *ₘ Z)) := by
    simp only [powM, one_mulM M]
    rw [M.mul_assoc (ofNatM M 3) (nu *ₘ Z),
        M.mul_assoc nu Z,
        M.mul_comm Z (nu *ₘ nu *ₘ nu),
        ← M.mul_assoc nu (nu *ₘ nu *ₘ nu) Z]
    congr 1; congr 1
    exact M.mul_comm nu (nu *ₘ nu *ₘ nu)
  rwa [h3_eq] at hm

/-- **Exact small-data dynamic invariance:** if `E` and `Y` are differentiable
    with `E'(t) <= 0` and `Y'(t) <= 0` on `[0, T]`, then the product `E(t) * Y(t)`
    is nonincreasing (`E(T)*Y(T) <= E(0)*Y(0)`), preserving the small-data
    threshold `C4 * (E * Y) <= nu^4` for ALL `t >= 0`. -/
theorem ns3d_small_data_persists
    (E Y E' Y' : α → α) (T : α) (hT : Zₘ ≤ₘ T)
    (hE_d : ∀ t, Zₘ ≤ₘ t → t ≤ₘ T → M.HasDeriv E E' t)
    (hY_d : ∀ t, Zₘ ≤ₘ t → t ≤ₘ T → M.HasDeriv Y Y' t)
    (hE_nn : ∀ t, Zₘ ≤ₘ t → t ≤ₘ T → Zₘ ≤ₘ E t)
    (hY_nn : ∀ t, Zₘ ≤ₘ t → t ≤ₘ T → Zₘ ≤ₘ Y t)
    (hE'_np : ∀ t, Zₘ ≤ₘ t → t ≤ₘ T → E' t ≤ₘ Zₘ)
    (hY'_np : ∀ t, Zₘ ≤ₘ t → t ≤ₘ T → Y' t ≤ₘ Zₘ) :
    (E T *ₘ Y T) ≤ₘ (E Zₘ *ₘ Y Zₘ) := by
  apply M.noninc_of_deriv_nonpos (fun t => E t *ₘ Y t) (fun t => (E' t *ₘ Y t) +ₘ (E t *ₘ Y' t)) T hT
    (fun t ht0 htT => M.hasDeriv_mul E E' Y Y' t (hE_d t ht0 htT) (hY_d t ht0 htT))
  intro t ht0 htT
  have h1 : (E' t *ₘ Y t) ≤ₘ Zₘ := by
    have := mul_le_mul_of_nonneg_rightM M (hY_nn t ht0 htT) (hE'_np t ht0 htT)
    rwa [zero_mulM M] at this
  have h2 : (E t *ₘ Y' t) ≤ₘ Zₘ := by
    have := M.mul_le_mul_of_nonneg_left (E t) (Y' t) Zₘ (hE_nn t ht0 htT) (hY'_np t ht0 htT)
    rwa [mul_zeroM M] at this
  have hsum := add_le_addM M h1 h2
  rwa [M.add_zero] at hsum

/-- **Exact Bernoulli Blowup-Time Lower Bound (`Y' <= c * Y^3`):**
    If `Y > 0` on `[0, T]` satisfies the 3D enstrophy ODE `Y'(t) <= c * Y(t)^3`,
    and `g(t) = 1 / Y(t)^2 + 2 * c * t` has derivative
      `g'(t) = 2 * (c * Y(t)^3 - Y'(t)) / Y(t)^3 >= 0`,
    then **`Y(0)^2 / Y(T)^2 >= 1 - 2 * c * Y(0)^2 * T`**, i.e.,
      `Y(T)^2 * (1 - 2 * c * Y(0)^2 * T) <= Y(0)^2`.
    Thus NO blowup can occur before `T* = 1 / (2 * c * Y(0)^2)`. -/
theorem ns3d_blowup_time_lower_bound
    (Y Y' : α → α) (c T : α) (hT : Zₘ ≤ₘ T)
    (hY_d : ∀ t, Zₘ ≤ₘ t → t ≤ₘ T → M.HasDeriv Y Y' t)
    (hY0_pos : Zₘ <ₘ Y Zₘ) (hYT_pos : Zₘ <ₘ Y T)
    (hY_pos : ∀ t, Zₘ ≤ₘ t → t ≤ₘ T → Zₘ <ₘ Y t)
    (hode : ∀ t, Zₘ ≤ₘ t → t ≤ₘ T → Y' t ≤ₘ (c *ₘ powM M (Y t) 3)) :
    ((Y T *ₘ Y T) *ₘ subM M Iₘ (ofNatM M 2 *ₘ (c *ₘ ((Y Zₘ *ₘ Y Zₘ) *ₘ T)))) ≤ₘ
      (Y Zₘ *ₘ Y Zₘ) := by
  let two := ofNatM M 2
  let f : α → α := fun t => M.neg (M.inv (Y t *ₘ Y t) +ₘ (two *ₘ (c *ₘ t)))
  let f' : α → α := fun t =>
    M.neg (M.neg ((Y' t *ₘ Y t +ₘ Y t *ₘ Y' t) *ₘ M.inv ((Y t *ₘ Y t) *ₘ (Y t *ₘ Y t))) +ₘ
           ((Zₘ *ₘ (c *ₘ t) +ₘ two *ₘ (Zₘ *ₘ t +ₘ c *ₘ Iₘ))))
  have hf_d : ∀ t, Zₘ ≤ₘ t → t ≤ₘ T → M.HasDeriv f f' t := by
    intro t ht0 htT
    have hYt : Zₘ <ₘ Y t := hY_pos t ht0 htT
    have hYsq_ne : (Y t *ₘ Y t) ≠ Zₘ := by
      have hsq : Zₘ <ₘ (Y t *ₘ Y t) := by
        have := M.mul_lt_mul_of_pos_left (Y t) Zₘ (Y t) hYt hYt
        rwa [mul_zeroM M] at this
      exact ne_zero_of_posM M hsq
    have h1 := M.hasDeriv_inv (fun s => Y s *ₘ Y s) (fun s => Y' s *ₘ Y s +ₘ Y s *ₘ Y' s) t hYsq_ne
      (M.hasDeriv_mul Y Y' Y Y' t (hY_d t ht0 htT) (hY_d t ht0 htT))
    have h2 := M.hasDeriv_mul (fun _ => two) (fun _ => Zₘ) (fun s => c *ₘ s) (fun s => Zₘ *ₘ s +ₘ c *ₘ Iₘ) t
      (M.hasDeriv_const two t)
      (M.hasDeriv_mul (fun _ => c) (fun _ => Zₘ) (fun s => s) (fun _ => Iₘ) t
        (M.hasDeriv_const c t) (M.hasDeriv_id t))
    exact M.hasDeriv_neg _ _ t (M.hasDeriv_add _ _ _ _ t h1 h2)
  have hnoninc : f T ≤ₘ f Zₘ := by
    apply M.noninc_of_deriv_nonpos f f' T hT hf_d
    intro t ht0 htT
    have hYt : Zₘ <ₘ Y t := hY_pos t ht0 htT
    have hYsq_pos : Zₘ <ₘ (Y t *ₘ Y t) := by
      have := M.mul_lt_mul_of_pos_left (Y t) Zₘ (Y t) hYt hYt
      rwa [mul_zeroM M] at this
    have hY3_pos : Zₘ <ₘ powM M (Y t) 3 := by
      simp only [powM, one_mulM M]
      have h3 := M.mul_lt_mul_of_pos_left (Y t *ₘ Y t) Zₘ (Y t) hYsq_pos hYt
      rwa [mul_zeroM M] at h3
    have hY4_pos : Zₘ <ₘ ((Y t *ₘ Y t) *ₘ (Y t *ₘ Y t)) := by
      have := M.mul_lt_mul_of_pos_left (Y t *ₘ Y t) Zₘ (Y t *ₘ Y t) hYsq_pos hYsq_pos
      rwa [mul_zeroM M] at this
    have hY4_ne : ((Y t *ₘ Y t) *ₘ (Y t *ₘ Y t)) ≠ Zₘ := ne_zero_of_posM M hY4_pos
    have hY4_inv_nn : Zₘ ≤ₘ M.inv ((Y t *ₘ Y t) *ₘ (Y t *ₘ Y t)) := by
      rcases M.le_total Zₘ (M.inv ((Y t *ₘ Y t) *ₘ (Y t *ₘ Y t))) with h | h
      · exact h
      · have hm := M.mul_le_mul_of_nonneg_left _ _ _ (M.le_of_lt _ _ hY4_pos) h
        rw [M.mul_inv _ hY4_ne, mul_zeroM M] at hm
        exact False.elim (M.lt_irrefl _ (M.lt_of_lt_of_le _ _ _ (zero_lt_oneM M) hm))
    have hnn : ∀ x : α, M.neg (M.neg x) = x := by
      intro x
      have e := congrArg (fun y => M.add x y) (M.add_neg (M.neg x))
      rw [← M.add_assoc, M.add_neg, zero_addM M, M.add_zero] at e
      exact e
    have hneg_add : ∀ x y : α, M.neg (x +ₘ y) = (M.neg x +ₘ M.neg y) := by
      intro x y
      have e : (x +ₘ y) +ₘ (M.neg x +ₘ M.neg y) = Zₘ := by
        rw [M.add_assoc x y, M.add_comm (M.neg x) (M.neg y),
            ← M.add_assoc y (M.neg y) (M.neg x), M.add_neg, zero_addM M, M.add_neg]
      have e2 := congrArg (fun z => M.add (M.neg (x +ₘ y)) z) e
      rw [← M.add_assoc, neg_addM M, zero_addM M, M.add_zero] at e2
      exact e2.symm
    have hsimp_f' : f' t =
        subM M ((Y' t *ₘ Y t +ₘ Y t *ₘ Y' t) *ₘ M.inv ((Y t *ₘ Y t) *ₘ (Y t *ₘ Y t))) (two *ₘ c) := by
      dsimp [f', subM]
      rw [zero_mulM M, zero_mulM M, zero_addM M, zero_addM M, M.mul_one, hneg_add, hnn]
    rw [hsimp_f']
    apply sub_nonpos_of_leM M
    have h2Y'Y : (Y' t *ₘ Y t +ₘ Y t *ₘ Y' t) = (two *ₘ (Y' t *ₘ Y t)) := by
      dsimp [two, ofNatM]
      rw [zero_addM M, add_mulM M, one_mulM M, M.mul_comm (Y t) (Y' t)]
    have hbound : (two *ₘ (Y' t *ₘ Y t)) ≤ₘ (two *ₘ (c *ₘ ((Y t *ₘ Y t) *ₘ (Y t *ₘ Y t)))) := by
      have h1 := mul_le_mul_of_nonneg_rightM M (M.le_of_lt _ _ hYt) (hode t ht0 htT)
      have h2 := M.mul_le_mul_of_nonneg_left two _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) h1
      have heq : (c *ₘ powM M (Y t) 3) *ₘ Y t = c *ₘ ((Y t *ₘ Y t) *ₘ (Y t *ₘ Y t)) := by
        simp only [powM, one_mulM M, M.mul_assoc]
      rwa [heq] at h2
    rw [h2Y'Y]
    have hm := mul_le_mul_of_nonneg_rightM M hY4_inv_nn hbound
    have hR : ((two *ₘ (c *ₘ ((Y t *ₘ Y t) *ₘ (Y t *ₘ Y t)))) *ₘ M.inv ((Y t *ₘ Y t) *ₘ (Y t *ₘ Y t))) =
        (two *ₘ c) := by
      rw [M.mul_assoc two (c *ₘ ((Y t *ₘ Y t) *ₘ (Y t *ₘ Y t))),
          M.mul_assoc c ((Y t *ₘ Y t) *ₘ (Y t *ₘ Y t)),
          M.mul_inv _ hY4_ne, M.mul_one]
    rwa [hR] at hm
  -- Unwrap - (1/Y(T)^2 + 2cT) <= - (1/Y(0)^2) -> 1/Y(0)^2 <= 1/Y(T)^2 + 2cT
  have hinv_ineq : M.inv (Y Zₘ *ₘ Y Zₘ) ≤ₘ
      (M.inv (Y T *ₘ Y T) +ₘ (two *ₘ (c *ₘ T))) := by
    have h0 : f Zₘ = M.neg (M.inv (Y Zₘ *ₘ Y Zₘ)) := by
      dsimp [f]; rw [mul_zeroM M, mul_zeroM M, M.add_zero]
    rw [h0] at hnoninc
    dsimp [f] at hnoninc
    have h1 := M.add_le_add_left
      (M.inv (Y T *ₘ Y T) +ₘ (two *ₘ (c *ₘ T))) _ _ hnoninc
    rw [M.add_neg] at h1
    have h2 := add_le_add_rightM M h1 (c := M.inv (Y Zₘ *ₘ Y Zₘ))
    rw [zero_addM M, M.add_assoc, neg_addM M, M.add_zero] at h2
    exact h2
  have hY0sq_pos : Zₘ <ₘ (Y Zₘ *ₘ Y Zₘ) := by
    have := M.mul_lt_mul_of_pos_left (Y Zₘ) Zₘ (Y Zₘ) hY0_pos hY0_pos
    rwa [mul_zeroM M] at this
  have hYTsq_pos : Zₘ <ₘ (Y T *ₘ Y T) := by
    have := M.mul_lt_mul_of_pos_left (Y T) Zₘ (Y T) hYT_pos hYT_pos
    rwa [mul_zeroM M] at this
  have hprod_nn : Zₘ ≤ₘ ((Y Zₘ *ₘ Y Zₘ) *ₘ (Y T *ₘ Y T)) :=
    mul_nonnegM M (M.le_of_lt _ _ hY0sq_pos) (M.le_of_lt _ _ hYTsq_pos)
  have hmul := M.mul_le_mul_of_nonneg_left _ _ _ hprod_nn hinv_ineq
  have hL : (((Y Zₘ *ₘ Y Zₘ) *ₘ (Y T *ₘ Y T)) *ₘ M.inv (Y Zₘ *ₘ Y Zₘ)) = (Y T *ₘ Y T) := by
    rw [M.mul_comm (Y Zₘ *ₘ Y Zₘ), M.mul_assoc,
        M.mul_inv _ (ne_zero_of_posM M hY0sq_pos), M.mul_one]
  have hR : (((Y Zₘ *ₘ Y Zₘ) *ₘ (Y T *ₘ Y T)) *ₘ (M.inv (Y T *ₘ Y T) +ₘ (two *ₘ (c *ₘ T)))) =
      (Y Zₘ *ₘ Y Zₘ) +ₘ ((Y T *ₘ Y T) *ₘ (two *ₘ (c *ₘ ((Y Zₘ *ₘ Y Zₘ) *ₘ T)))) := by
    rw [M.mul_add]
    congr 1
    · rw [M.mul_assoc, M.mul_inv _ (ne_zero_of_posM M hYTsq_pos), M.mul_one]
    · rw [M.mul_comm (Y Zₘ *ₘ Y Zₘ) (Y T *ₘ Y T), M.mul_assoc (Y T *ₘ Y T)]
      congr 1
      rw [M.mul_comm (Y Zₘ *ₘ Y Zₘ) (two *ₘ (c *ₘ T)),
          M.mul_assoc two (c *ₘ T),
          M.mul_assoc c T,
          M.mul_comm T (Y Zₘ *ₘ Y Zₘ)]
  rw [hL, hR] at hmul
  have hsub := add_le_add_rightM M hmul
    (c := M.neg ((Y T *ₘ Y T) *ₘ (two *ₘ (c *ₘ ((Y Zₘ *ₘ Y Zₘ) *ₘ T)))))
  rw [M.add_assoc, M.add_neg, M.add_zero] at hsub
  have hEq : ((Y T *ₘ Y T) +ₘ M.neg ((Y T *ₘ Y T) *ₘ (two *ₘ (c *ₘ ((Y Zₘ *ₘ Y Zₘ) *ₘ T))))) =
      ((Y T *ₘ Y T) *ₘ subM M Iₘ (two *ₘ (c *ₘ ((Y Zₘ *ₘ Y Zₘ) *ₘ T)))) := by
    dsimp [subM]
    rw [M.mul_add, M.mul_one, mul_neg_eqM M]
  rwa [← hEq]

/-- **Beale-Kato-Majda / Prodi-Serrin-Ladyzhenskaya Gronwall Regularity Theorem:**
    Whenever `Y` and `G` are differentiable with `HasDeriv Y Y'`, `HasDeriv G g`,
    `G(0) = 0`, and `Y'(t) <= g(t) * Y(t)` on `[0, T]`, the integrating factor
      `h(t) = Y(t) * exp(-G(t))`
    has exact derivative `h'(t) = (Y'(t) - g(t) * Y(t)) * exp(-G(t)) <= 0`,
    yielding `Y(T) <= Y(0) * exp(G(T))`. -/
theorem ns3d_gronwall_bkm_lps
    (Y Y' g G : α → α) (T : α) (hT : Zₘ ≤ₘ T)
    (hY_d : ∀ t, Zₘ ≤ₘ t → t ≤ₘ T → M.HasDeriv Y Y' t)
    (hG_d : ∀ t, Zₘ ≤ₘ t → t ≤ₘ T → M.HasDeriv G g t)
    (hG0 : G Zₘ = Zₘ)
    (hode : ∀ t, Zₘ ≤ₘ t → t ≤ₘ T → Y' t ≤ₘ (g t *ₘ Y t)) :
    Y T ≤ₘ (Y Zₘ *ₘ M.exp (G T)) := by
  let h : α → α := fun t => Y t *ₘ M.exp (M.neg (G t))
  let h' : α → α := fun t =>
    (Y' t *ₘ M.exp (M.neg (G t))) +ₘ (Y t *ₘ (M.neg (g t) *ₘ M.exp (M.neg (G t))))
  have hnoninc : h T ≤ₘ h Zₘ := by
    apply M.noninc_of_deriv_nonpos h h' T hT
      (fun t ht0 htT =>
        M.hasDeriv_mul Y Y' (fun s => M.exp (M.neg (G s)))
          (fun s => M.neg (g s) *ₘ M.exp (M.neg (G s))) t
          (hY_d t ht0 htT)
          (M.hasDeriv_exp_comp (fun s => M.neg (G s)) (fun s => M.neg (g s)) t
            (M.hasDeriv_neg G g t (hG_d t ht0 htT))))
    intro t ht0 htT
    have hEq : h' t = subM M (Y' t) (g t *ₘ Y t) *ₘ M.exp (M.neg (G t)) := by
      dsimp [h', subM]
      rw [← M.mul_assoc (Y t) (M.neg (g t)),
          ← add_mulM M,
          mul_neg_eqM M,
          M.mul_comm (Y t) (g t)]
    rw [hEq]
    have hsub : subM M (Y' t) (g t *ₘ Y t) ≤ₘ Zₘ :=
      sub_nonpos_of_leM M (hode t ht0 htT)
    have hexp_nn : Zₘ ≤ₘ M.exp (M.neg (G t)) := M.le_of_lt _ _ (M.exp_pos _)
    have hm := mul_le_mul_of_nonneg_rightM M hexp_nn hsub
    rwa [zero_mulM M] at hm
  have hneg0 : M.neg Zₘ = Zₘ := by
    have := M.add_neg Zₘ
    rwa [zero_addM M] at this
  have hh0 : h Zₘ = Y Zₘ := by
    dsimp [h]; rw [hG0, hneg0, M.exp_zero, M.mul_one]
  rw [hh0] at hnoninc
  have hm := mul_le_mul_of_nonneg_rightM M (M.le_of_lt _ _ (M.exp_pos (G T))) hnoninc
  have hL : (h T *ₘ M.exp (G T)) = Y T := by
    dsimp [h]
    rw [M.mul_assoc, ← M.exp_add, neg_addM M, M.exp_zero, M.mul_one]
  rwa [hL] at hm

end FieldCore

end NavierStokes3DCore
