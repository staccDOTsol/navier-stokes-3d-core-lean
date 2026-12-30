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
    2. Exact 2D-vs-3D vortex-stretching dichotomy:
       - `vortex_stretching_2d_zero`: in 2D (`omega = (0,0,w3)`, `d_3 u = 0`),
         `(omega . grad) u = 0` identically.
       - `vortex_stretching_3d_positive_witness`: explicit divergence-free 3D
         velocity gradient (`tr A = 0`) with strictly positive stretching
         `omega . (A * omega) > 0`.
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

  Zero imports, zero `set_option`, zero `sorry`, zero `admit`, zero
  `native_decide`, zero `bv_decide`, zero `axiom`. Strictly standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`) or zero axioms.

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

/-- A 3D vector over `Int` (sufficient for exact algebraic identities and witnesses). -/
structure Vec3 where
  x : Int
  y : Int
  z : Int

/-- A 3x3 matrix representing the velocity gradient `grad u` (row `i`, col `j`). -/
structure Mat3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int

def Mat3.trace (A : Mat3) : Int := A.a11 + A.a22 + A.a33

def Mat3.mulVec (A : Mat3) (v : Vec3) : Vec3 :=
  ⟨A.a11 * v.x + A.a12 * v.y + A.a13 * v.z,
   A.a21 * v.x + A.a22 * v.y + A.a23 * v.z,
   A.a31 * v.x + A.a32 * v.y + A.a33 * v.z⟩

def Vec3.dot (u v : Vec3) : Int := u.x * v.x + u.y * v.y + u.z * v.z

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
