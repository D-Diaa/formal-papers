module

public import PaperLib.Algebra.ClusterScattering.HyperplaneChamber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Incoming Wall Neighborhoods and Codimension-2 Square Geometry

This module builds the local hyperplane-arrangement geometry around incoming walls and
codimension-2 wall intersections required to construct and mutate the formal cluster scattering
diagram over `ℚ`:

- `NearNeg`: chamber pairs adjacent across `a₀` near `-p*(a₀)` (with prescribed `e_k`-sign when
  `p*(a₀)_k = 0`).
- `nearNeg_orth_paths`: connecting paths between `NearNeg` pairs using only walls orthogonal to
  `a₀` under `scSkewForm`.
- `exists_codim2_square`: codimension-2 square paths around `a₀^⊥ ∩ e_k^⊥` for the bounded-`n_k`
  lemma.

## Main declarations

- `TauCeti.dotQ_neg_pStarQ`, `TauCeti.dotQ_neg_pStarQ_self`, `TauCeti.dotQ_neg_pStarQ_eq_zero_iff`,
  `TauCeti.weightedDotQ_self_pos`, `TauCeti.weightedDotQ_comm`, `TauCeti.toRatVec_ne_zero`,
  `TauCeti.dotQ_neg_right`: rational pairing identities linking `dotQ`, `pStarQ`, and `scSkewForm`.
- `TauCeti.NearNeg`, `TauCeti.ChamberPath.weakenCone`, `TauCeti.exists_nearNeg`,
  `TauCeti.exists_nearNeg_with_ek_sign`, `TauCeti.nearNeg_orth_paths`: incoming wall neighborhoods
  around `-p*(a₀)` and parallel orthogonal chamber paths.
- `TauCeti.exists_codim2_square`: codimension-2 square geometry around `a₀^⊥ ∩ e_k^⊥`.
- `TauCeti.exists_nearNeg_rank2`: non-vacuity witness exhibiting a `NearNeg` chamber pair on the
  rank-2 skew-symmetric type-$A_2$ exchange matrix.
-/

@[expose] public section

namespace TauCeti

section WallNeighborhoodSection

/-- `dotQ d b (-pStarQ B₀ (toRatVec a))` equals `-scSkewForm B₀ d (toIntVec a) (toIntVec b)`. -/
theorem dotQ_neg_pStarQ {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB : B₀.IsSkewSymmetrizer d) (a b : I → ℕ) :
    dotQ d b (-pStarQ B₀ (toRatVec a)) = -(scSkewForm B₀ d (toIntVec a) (toIntVec b) : ℚ) := by
  have hcast_a : toRatVec a = fun i ↦ ((toIntVec a i : ℤ) : ℚ) := by
    ext i; simp [toRatVec_apply, toIntVec_apply]
  have hcast_b : toRatVec b = fun i ↦ ((toIntVec b i : ℤ) : ℚ) := by
    ext i; simp [toRatVec_apply, toIntVec_apply]
  change weightedDotQ d (toRatVec b) (-pStarQ B₀ (toRatVec a)) = _
  rw [weightedDotQ_neg_right, hcast_a, hcast_b, pStarQ_intCast, weightedDotQ_intCast,
    weightedDot_pStar_eq_scSkewForm hB]

/-- Every exponent vector `a` is orthogonal to `-pStarQ B₀ (toRatVec a)` under `dotQ d`. -/
theorem dotQ_neg_pStarQ_self {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB : B₀.IsSkewSymmetrizer d) (a : I → ℕ) :
    dotQ d a (-pStarQ B₀ (toRatVec a)) = 0 := by
  rw [dotQ_neg_pStarQ hB, scSkewForm_self hB]; simp

/-- Orthogonality to `-pStarQ B₀ (toRatVec a)` under `dotQ d` is equivalent to vanishing of
`scSkewForm B₀ d (toIntVec a) (toIntVec b)`. -/
theorem dotQ_neg_pStarQ_eq_zero_iff {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB : B₀.IsSkewSymmetrizer d) (a b : I → ℕ) :
    dotQ d b (-pStarQ B₀ (toRatVec a)) = 0 ↔ scSkewForm B₀ d (toIntVec a) (toIntVec b) = 0 := by
  rw [dotQ_neg_pStarQ hB, neg_eq_zero, Int.cast_eq_zero]

/-- Positive definiteness of `weightedDotQ d` when `∀ i, 0 < d i`. -/
theorem weightedDotQ_self_pos {I : Type*} [Fintype I] {d : I → ℤ}
    (hd : ∀ i, 0 < d i) {v : I → ℚ} (hv : v ≠ 0) :
    0 < weightedDotQ d v v := by
  rw [weightedDotQ_def]
  have hex : ∃ k : I, v k ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨k, hk⟩ := hex
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · have hdi : (0 : ℚ) < d i := by exact_mod_cast hd i
    have hsq : 0 ≤ v i * v i := mul_self_nonneg (v i)
    nlinarith
  · have hdk : (0 : ℚ) < d k := by exact_mod_cast hd k
    have hsq : 0 < v k * v k := mul_self_pos.mpr hk
    nlinarith

/-- Symmetry of the weighted rational inner product `weightedDotQ d`. -/
theorem weightedDotQ_comm {I : Type*} [Fintype I] (d : I → ℤ) (x y : I → ℚ) :
    weightedDotQ d x y = weightedDotQ d y x := by
  simp only [weightedDotQ_def]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- `toRatVec` sends nonzero natural vectors to nonzero rational vectors. -/
theorem toRatVec_ne_zero {I : Type*} {a : I → ℕ} (ha : a ≠ 0) : toRatVec a ≠ 0 := by
  intro h
  apply ha
  ext i
  have hi : (a i : ℚ) = 0 := congr_fun h i
  exact Nat.cast_eq_zero.mp hi

/-- A pair of chambers `(σ₁, σ₂)` adjacent across `a₀` near the incoming direction `-p*(a₀)`. -/
def NearNeg {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (B₀ : Matrix I I ℤ) (a₀ : I → ℕ) (σ₁ σ₂ : Chamber A d) : Prop :=
  Adjacent A d a₀ σ₁ σ₂ ∧
    ∀ a ∈ A, dotQ d a (-pStarQ B₀ (toRatVec a₀)) ≠ 0 →
      σ₁.sign a = decide (0 < dotQ d a (-pStarQ B₀ (toRatVec a₀)))

/-- Negation in the second argument of `dotQ d a`. -/
theorem dotQ_neg_right {I : Type*} [Fintype I] (d : I → ℤ) (a : I → ℕ) (q : I → ℚ) :
    dotQ d a (-q) = -dotQ d a q :=
  weightedDotQ_neg_right d (toRatVec a) q

/-- Weaken the cone constraint on a `ChamberPath`. -/
def ChamberPath.weakenCone {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C₁ C₂ : Finset (I → ℚ)} (hsub : C₁ ⊆ C₂) {σ₁ σ₂ : Chamber A d} :
    ChamberPath A d C₂ σ₁ σ₂ → ChamberPath A d C₁ σ₁ σ₂
  | .nil σ hσ => .nil σ (let ⟨q, hq, hc⟩ := hσ; ⟨q, hq, fun c h ↦ hc c (hsub h)⟩)
  | .cons h₁ hadj p =>
    .cons (let ⟨q, hq, hc⟩ := h₁; ⟨q, hq, fun c h ↦ hc c (hsub h)⟩) hadj (p.weakenCone hsub)

@[simp] theorem pathWalls_weakenCone {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C₁ C₂ : Finset (I → ℚ)} (hsub : C₁ ⊆ C₂) {σ₁ σ₂ : Chamber A d}
    (p : ChamberPath A d C₂ σ₁ σ₂) :
    pathWalls (p.weakenCone hsub) = pathWalls p := by
  induction p with
  | nil _ _ => rfl
  | cons _ _ _ ih => simp [ChamberPath.weakenCone, pathWalls_cons, ih]

@[simp] theorem pathSum_weakenCone {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C₁ C₂ : Finset (I → ℚ)} (hsub : C₁ ⊆ C₂) (ω : Chamber A d → Chamber A d → ℚ)
    {σ₁ σ₂ : Chamber A d} (p : ChamberPath A d C₂ σ₁ σ₂) :
    pathSum ω (p.weakenCone hsub) = pathSum ω p := by
  induction p with
  | nil _ _ => rfl
  | cons _ _ _ ih => simp [ChamberPath.weakenCone, pathSum_cons, ih]

@[simp] theorem pathProd_weakenCone {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C₁ C₂ : Finset (I → ℚ)} (hsub : C₁ ⊆ C₂) {G : Type*} [Monoid G]
    (f : Chamber A d → Chamber A d → G) {σ₁ σ₂ : Chamber A d}
    (p : ChamberPath A d C₂ σ₁ σ₂) :
    pathProd f (p.weakenCone hsub) = pathProd f p := by
  induction p with
  | nil _ _ => rfl
  | cons _ _ _ ih => simp [ChamberPath.weakenCone, pathProd_cons, ih]

private theorem exists_ker_dot_ne_zero {I : Type*} [Fintype I] {d : I → ℤ}
    (hd : ∀ i, 0 < d i) {a₀ b : I → ℕ}
    (ha₀ : IsPrimVec a₀) (hb : IsPrimVec b) (hne : b ≠ a₀) :
    ∃ u : I → ℚ, dotQ d a₀ u = 0 ∧ dotQ d b u ≠ 0 := by
  set v₀ : I → ℚ := toRatVec a₀
  set v₁ : I → ℚ := toRatVec b
  have hv₀_pos : 0 < weightedDotQ d v₀ v₀ := weightedDotQ_self_pos hd (toRatVec_ne_zero ha₀.1)
  set w : I → ℚ := (weightedDotQ d v₀ v₀) • v₁ - (weightedDotQ d v₀ v₁) • v₀
  have hw0 : dotQ d a₀ w = 0 := by
    change weightedDotQ d v₀ w = 0
    simp only [w, sub_eq_add_neg, weightedDotQ_add_right, weightedDotQ_neg_right,
      weightedDotQ_smul_right]
    ring
  have hw_ne : w ≠ 0 := by
    simp only [w, sub_eq_add_neg, ← neg_smul]
    exact primVec_linear_comb_ne_zero hb ha₀ hne (Or.inl hv₀_pos.ne')
  have hww_pos : 0 < weightedDotQ d w w := weightedDotQ_self_pos hd hw_ne
  have hww_eq : weightedDotQ d w w = weightedDotQ d v₀ v₀ * dotQ d b w := by
    calc weightedDotQ d w w
        = weightedDotQ d v₀ v₀ * weightedDotQ d v₁ w -
            weightedDotQ d v₀ v₁ * weightedDotQ d v₀ w := by
          simp only [w, sub_eq_add_neg, weightedDotQ_add_left, weightedDotQ_neg_left,
            weightedDotQ_smul_left]
      _ = weightedDotQ d v₀ v₀ * dotQ d b w := by
          have h0 : weightedDotQ d v₀ w = 0 := hw0
          rw [h0, mul_zero, sub_zero]; rfl
  refine ⟨w, hw0, fun hbw ↦ ?_⟩
  rw [hbw, mul_zero] at hww_eq
  linarith

private theorem nearNeg_of_avoid_vec {I : Type*} [Fintype I]
    {A : Finset (I → ℕ)} {d : I → ℤ} {B₀ : Matrix I I ℤ}
    (hB : B₀.IsSkewSymmetrizer d) {a₀ : I → ℕ} (ha₀ : a₀ ∈ A) (ha₀_ne : a₀ ≠ 0)
    {v : I → ℚ} (hv₀ : dotQ d a₀ v = 0)
    (hv : ∀ a ∈ A, a ≠ a₀ → dotQ d a (-pStarQ B₀ (toRatVec a₀)) = 0 → dotQ d a v ≠ 0) :
    ∃ σ₁ σ₂ : Chamber A d, NearNeg A d B₀ a₀ σ₁ σ₂ ∧
      ∀ a ∈ A, a ≠ a₀ → dotQ d a (-pStarQ B₀ (toRatVec a₀)) = 0 →
        σ₁.sign a = decide (0 < dotQ d a v) := by
  classical
  set qstar : I → ℚ := -pStarQ B₀ (toRatVec a₀)
  set Ane : Finset (I → ℕ) := A.filter (fun a ↦ dotQ d a qstar ≠ 0)
  obtain ⟨ε, hε, hbd⟩ := exists_small_pos_for_bounds Ane
    (fun a ↦ |dotQ d a qstar|) (fun a ↦ dotQ d a v)
    (fun a ha ↦ abs_pos.mpr (Finset.mem_filter.mp ha).2)
  set q₀ : I → ℚ := qstar + ε • v
  have hq₀_a₀ : dotQ d a₀ q₀ = 0 := by
    rw [dotQ_add_right, dotQ_smul_right, dotQ_neg_pStarQ_self hB, hv₀, mul_zero, add_zero]
  have hq₀_same : ∀ a ∈ A, dotQ d a qstar ≠ 0 →
      (0 < dotQ d a qstar → 0 < dotQ d a q₀) ∧ (dotQ d a qstar < 0 → dotQ d a q₀ < 0) := by
    intro a ha hne
    have hb := hbd a (Finset.mem_filter.mpr ⟨ha, hne⟩)
    have hsum : dotQ d a q₀ = dotQ d a qstar + ε * dotQ d a v := by
      rw [dotQ_add_right, dotQ_smul_right]
    have habs : |ε * dotQ d a v| < |dotQ d a qstar| := by
      rw [abs_mul, abs_of_pos hε]; exact hb
    have hlt := abs_lt.mp habs
    constructor
    · intro hpos; rw [abs_of_pos hpos] at hlt; linarith
    · intro hneg; rw [abs_of_neg hneg] at hlt; linarith
  have hq₀_ne : ∀ a ∈ A, a ≠ a₀ → dotQ d a q₀ ≠ 0 := by
    intro a ha hne_a
    by_cases h0 : dotQ d a qstar = 0
    · rw [dotQ_add_right, dotQ_smul_right, h0, zero_add]
      exact mul_ne_zero hε.ne' (hv a ha hne_a h0)
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · exact ((hq₀_same a ha h0).2 hlt).ne
      · exact ((hq₀_same a ha h0).1 hgt).ne'
  obtain ⟨σ₁, σ₂, hadj, _, _, hsign⟩ := exists_adjacent_of_wall_point (C := ∅) hB.pos ha₀ ha₀_ne
    (fun _ h ↦ absurd h (Finset.notMem_empty _)) hq₀_a₀ hq₀_ne
  refine ⟨σ₁, σ₂, ⟨hadj, fun a ha hne ↦ ?_⟩, fun a ha hne_a h0 ↦ ?_⟩
  · have hne_a : a ≠ a₀ := by
      intro heq; subst heq; exact hne (dotQ_neg_pStarQ_self hB a)
    rw [hsign a ha hne_a]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [not_lt.mpr hlt.le, not_lt.mpr ((hq₀_same a ha hne).2 hlt).le]
    · simp [hgt, (hq₀_same a ha hne).1 hgt]
  · rw [hsign a ha hne_a, dotQ_add_right, dotQ_smul_right, h0, zero_add]
    congr 1
    exact propext (mul_pos_iff_of_pos_left hε)

private def kerDotSubmodule {I : Type*} [Fintype I] (d : I → ℤ) (a₀ : I → ℕ) :
    Submodule ℚ (I → ℚ) where
  carrier := {v | dotQ d a₀ v = 0}
  add_mem' {x y} hx hy := by
    change dotQ d a₀ (x + y) = 0; rw [dotQ_add_right, hx, hy, add_zero]
  zero_mem' := by change weightedDotQ d (toRatVec a₀) 0 = 0; simp
  smul_mem' c {x} hx := by
    change dotQ d a₀ (c • x) = 0; rw [dotQ_smul_right, hx, mul_zero]

/-- Existence of a chamber pair `(σ₁, σ₂)` adjacent across `a₀` near `-p*(a₀)`. -/
theorem exists_nearNeg {I : Type*} [Fintype I]
    {A : Finset (I → ℕ)} {d : I → ℤ} {B₀ : Matrix I I ℤ}
    (hB : B₀.IsSkewSymmetrizer d) (hA : ∀ a ∈ A, IsPrimVec a)
    {a₀ : I → ℕ} (ha₀ : a₀ ∈ A) :
    ∃ σ₁ σ₂ : Chamber A d, NearNeg A d B₀ a₀ σ₁ σ₂ := by
  classical
  let S : Finset (I → ℚ) := (A.erase a₀).image toRatVec
  obtain ⟨v, hv_ker, hv⟩ := exists_avoid_linear_subspace (d := d) (kerDotSubmodule d a₀) S
    fun s hs ↦ by
      rcases Finset.mem_image.mp hs with ⟨b, hb, rfl⟩
      obtain ⟨hne, hbA⟩ := Finset.mem_erase.mp hb
      obtain ⟨u, hu0, hub⟩ := exists_ker_dot_ne_zero hB.pos (hA a₀ ha₀) (hA b hbA) hne
      exact ⟨u, hu0, hub⟩
  obtain ⟨σ₁, σ₂, hnn, _⟩ := nearNeg_of_avoid_vec hB ha₀ (hA a₀ ha₀).1 hv_ker
    fun a ha hne _ ↦ hv (toRatVec a) (Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hne, ha⟩, rfl⟩)
  exact ⟨σ₁, σ₂, hnn⟩

/-- When `p*(a₀)_k = 0` and `a₀ ≠ e_k`, there exists a `NearNeg` pair across `a₀` with prescribed
`e_k`-sign `s`. -/
theorem exists_nearNeg_with_ek_sign {I : Type*} [Fintype I] [DecidableEq I]
    {A : Finset (I → ℕ)} {d : I → ℤ} {B₀ : Matrix I I ℤ}
    (hB : B₀.IsSkewSymmetrizer d) (hA : ∀ a ∈ A, IsPrimVec a)
    {a₀ : I → ℕ} (ha₀ : a₀ ∈ A) (k : I) (hek : (Pi.single k 1 : I → ℕ) ∈ A)
    (hne : a₀ ≠ Pi.single k 1) (hp0 : pStar B₀ (toIntVec a₀) k = 0) (s : Bool) :
    ∃ σ₁ σ₂ : Chamber A d, NearNeg A d B₀ a₀ σ₁ σ₂ ∧ σ₁.sign (Pi.single k 1) = s := by
  classical
  let ek : I → ℕ := Pi.single k 1
  let S : Finset (I → ℚ) := (A.erase a₀).image toRatVec
  obtain ⟨v, hv_ker, hv⟩ := exists_avoid_linear_subspace (d := d) (kerDotSubmodule d a₀) S
    fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      obtain ⟨hbne, hbA⟩ := Finset.mem_erase.mp hb
      obtain ⟨u, hu0, hub⟩ := exists_ker_dot_ne_zero hB.pos (hA a₀ ha₀) (hA b hbA) hbne
      exact ⟨u, hu0, hub⟩
  have hvek : dotQ d ek v ≠ 0 :=
    hv (toRatVec ek) (Finset.mem_image.mpr ⟨ek, Finset.mem_erase.mpr ⟨hne.symm, hek⟩, rfl⟩)
  set v' : I → ℚ := if decide (0 < dotQ d ek v) = s then v else -v
  have hv'_ker : dotQ d a₀ v' = 0 := by
    by_cases h : decide (0 < dotQ d ek v) = s
    · simp only [v', h, ↓reduceIte]; exact hv_ker
    · simp only [v', h, ↓reduceIte, dotQ_neg_right, neg_eq_zero]; exact hv_ker
  have hv'_ne : ∀ a ∈ A, a ≠ a₀ → dotQ d a (-pStarQ B₀ (toRatVec a₀)) = 0 → dotQ d a v' ≠ 0 := by
    intro a ha hbne _
    have hva : dotQ d a v ≠ 0 :=
      hv (toRatVec a) (Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hbne, ha⟩, rfl⟩)
    by_cases h : decide (0 < dotQ d ek v) = s
    · simp only [v', h, ↓reduceIte]; exact hva
    · simp only [v', h, ↓reduceIte, dotQ_neg_right, neg_ne_zero]; exact hva
  have hek_qstar : dotQ d ek (-pStarQ B₀ (toRatVec a₀)) = 0 := by
    rw [dotQ_neg_pStarQ hB, ← weightedDot_pStar_eq_scSkewForm hB]
    have hti : toIntVec ek = Pi.single k 1 := by
      ext i; simp only [ek, toIntVec_apply, Pi.single_apply]; split_ifs <;> simp
    rw [hti, weightedDot_single_left, mul_one, hp0, mul_zero, Int.cast_zero, neg_zero]
  obtain ⟨σ₁, σ₂, hnn, hsign⟩ := nearNeg_of_avoid_vec hB ha₀ (hA a₀ ha₀).1 hv'_ker hv'_ne
  refine ⟨σ₁, σ₂, hnn, ?_⟩
  rw [hsign ek hek hne.symm hek_qstar]
  by_cases h : decide (0 < dotQ d ek v) = s
  · simp only [v', h, ↓reduceIte]
  · simp only [v', h, ↓reduceIte, dotQ_neg_right]
    rcases lt_or_gt_of_ne hvek with hlt | hgt
    · have hs : s = true := by cases s <;> simp_all [not_lt.mpr hlt.le]
      subst hs; simp [hlt]
    · have hs : s = false := by cases s <;> simp_all
      subst hs; simp [hgt.le]

/-- Any two `NearNeg` pairs across `a₀` are connected on `H_{a₀}^+` and `H_{a₀}^-` by paths
crossing only walls `b ≠ a₀` orthogonal to `a₀` under `scSkewForm B₀ d`. -/
theorem nearNeg_orth_paths {I : Type*} [Fintype I]
    {A : Finset (I → ℕ)} {d : I → ℤ} {B₀ : Matrix I I ℤ}
    (hB : B₀.IsSkewSymmetrizer d) (hA : ∀ a ∈ A, IsPrimVec a)
    {a₀ : I → ℕ} {σ₁ σ₂ σ₁' σ₂' : Chamber A d}
    (h : NearNeg A d B₀ a₀ σ₁ σ₂) (h' : NearNeg A d B₀ a₀ σ₁' σ₂') :
    (∃ p₁ : ChamberPath A d {toRatVec a₀} σ₁ σ₁',
      ∀ b ∈ pathWalls p₁, b ≠ a₀ ∧ scSkewForm B₀ d (toIntVec a₀) (toIntVec b) = 0) ∧
    (∃ p₂ : ChamberPath A d {-toRatVec a₀} σ₂ σ₂',
      ∀ b ∈ pathWalls p₂, b ≠ a₀ ∧ scSkewForm B₀ d (toIntVec a₀) (toIntVec b) = 0) := by
  classical
  set qstar : I → ℚ := -pStarQ B₀ (toRatVec a₀)
  set Ane : Finset (I → ℕ) := A.filter (fun a ↦ dotQ d a qstar ≠ 0)
  set Cnear : Finset (I → ℚ) :=
    Ane.image (fun a ↦ if 0 < dotQ d a qstar then toRatVec a else -toRatVec a)
  have hCnear : ∀ (σ : Chamber A d) (q : I → ℚ), InChamber A d σ q →
      (∀ a ∈ A, dotQ d a qstar ≠ 0 → σ.sign a = decide (0 < dotQ d a qstar)) →
      ConeCond Cnear d q := by
    intro σ q hq hsig c hc
    rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
    obtain ⟨haA, hane⟩ := Finset.mem_filter.mp ha
    have hqa := hq a haA
    rw [hsig a haA hane] at hqa
    by_cases hpos : 0 < dotQ d a qstar
    · simp only [hpos, decide_true, ↓reduceIte] at hqa ⊢; exact hqa
    · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte] at hqa ⊢
      rw [weightedDotQ_neg_left]; exact neg_pos.mpr hqa
  have hσ2_sig : ∀ {τ₁ τ₂ : Chamber A d}, NearNeg A d B₀ a₀ τ₁ τ₂ →
      ∀ a ∈ A, dotQ d a qstar ≠ 0 → τ₂.sign a = decide (0 < dotQ d a qstar) := by
    intro τ₁ τ₂ hnn a ha hne
    have hne_a : a ≠ a₀ := fun heq ↦ hne (heq ▸ dotQ_neg_pStarQ_self hB a₀)
    rw [← hnn.1.2.2.2 a ha hne_a]
    exact hnn.2 a ha hne
  have hInPos : ∀ {τ₁ τ₂ : Chamber A d}, NearNeg A d B₀ a₀ τ₁ τ₂ →
      InCone A d (insert (toRatVec a₀) Cnear) τ₁ := by
    intro τ₁ τ₂ hnn
    obtain ⟨q, hq⟩ := exists_point_inChamber τ₁
    refine ⟨q, hq, fun c hc ↦ ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · have hqa₀ := hq a₀ hnn.1.1
      rw [hnn.1.2.1] at hqa₀; simp only [↓reduceIte] at hqa₀; exact hqa₀
    · exact hCnear τ₁ q hq hnn.2 c hc'
  have hInNeg : ∀ {τ₁ τ₂ : Chamber A d}, NearNeg A d B₀ a₀ τ₁ τ₂ →
      InCone A d (insert (-toRatVec a₀) Cnear) τ₂ := by
    intro τ₁ τ₂ hnn
    obtain ⟨q, hq⟩ := exists_point_inChamber τ₂
    refine ⟨q, hq, fun c hc ↦ ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · have hqa₀ := hq a₀ hnn.1.1
      rw [hnn.1.2.2.1] at hqa₀
      simp only [Bool.false_eq_true, ↓reduceIte] at hqa₀
      rw [weightedDotQ_neg_left]; exact neg_pos.mpr hqa₀
    · exact hCnear τ₂ q hq (hσ2_sig hnn) c hc'
  obtain ⟨p₁, _, hp₁_mem⟩ := exists_chamberPath_inCone hB.pos hA (hInPos h) (hInPos h')
  obtain ⟨p₂, _, hp₂_mem⟩ := exists_chamberPath_inCone hB.pos hA (hInNeg h) (hInNeg h')
  have hsubPos : ({toRatVec a₀} : Finset (I → ℚ)) ⊆ insert (toRatVec a₀) Cnear :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  have hsubNeg : ({-toRatVec a₀} : Finset (I → ℚ)) ⊆ insert (-toRatVec a₀) Cnear :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  refine ⟨⟨p₁.weakenCone hsubPos, fun b hb ↦ ?_⟩, ⟨p₂.weakenCone hsubNeg, fun b hb ↦ ?_⟩⟩
  · rw [pathWalls_weakenCone] at hb
    obtain ⟨hbA, hsig_ne⟩ := (hp₁_mem b).mp hb
    refine ⟨fun heq ↦ hsig_ne (by rw [heq, h.1.2.1, h'.1.2.1]), ?_⟩
    rw [← dotQ_neg_pStarQ_eq_zero_iff hB]
    by_contra hne0
    exact hsig_ne (by rw [h.2 b hbA hne0, h'.2 b hbA hne0])
  · rw [pathWalls_weakenCone] at hb
    obtain ⟨hbA, hsig_ne⟩ := (hp₂_mem b).mp hb
    refine ⟨fun heq ↦ hsig_ne (by rw [heq, h.1.2.2.1, h'.1.2.2.1]), ?_⟩
    rw [← dotQ_neg_pStarQ_eq_zero_iff hB]
    by_contra hne0
    exact hsig_ne (by rw [hσ2_sig h b hbA hne0, hσ2_sig h' b hbA hne0])

private def kerTwoSubmodule {I : Type*} [Fintype I] (d : I → ℤ) (a₀ a₁ : I → ℕ) :
    Submodule ℚ (I → ℚ) where
  carrier := {v | dotQ d a₀ v = 0 ∧ dotQ d a₁ v = 0}
  add_mem' {x y} hx hy :=
    ⟨by change dotQ d a₀ (x + y) = 0; rw [dotQ_add_right, hx.1, hy.1, add_zero],
     by change dotQ d a₁ (x + y) = 0; rw [dotQ_add_right, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨by change weightedDotQ d (toRatVec a₀) 0 = 0; simp,
    by change weightedDotQ d (toRatVec a₁) 0 = 0; simp⟩
  smul_mem' c {x} hx :=
    ⟨by change dotQ d a₀ (c • x) = 0; rw [dotQ_smul_right, hx.1, mul_zero],
     by change dotQ d a₁ (c • x) = 0; rw [dotQ_smul_right, hx.2, mul_zero]⟩

/-- Codimension-2 square geometry around `a₀^⊥ ∩ e_k^⊥`: produces four chambers `(σ₁, σ₂, σ₃, σ₄)`
with `Adjacent e_k σ₁ σ₄`, `Adjacent e_k σ₂ σ₃`, and `Nodup` paths `pPos` on `H_{e_k}^+` and
`pNeg` on `H_{e_k}^-` crossing the same set of walls (containing `a₀`, excluding `e_k`, and
proportional to `a₀` on all coordinates `j ≠ k`). -/
theorem exists_codim2_square {I : Type*} [Fintype I] [DecidableEq I]
    {A : Finset (I → ℕ)} {d : I → ℤ}
    (hd : ∀ i, 0 < d i) (hA : ∀ a ∈ A, IsPrimVec a)
    (k : I) (hek : (Pi.single k 1 : I → ℕ) ∈ A)
    {a₀ : I → ℕ} (ha₀ : a₀ ∈ A) (hne : a₀ ≠ Pi.single k 1) :
    ∃ (σ₁ σ₂ σ₃ σ₄ : Chamber A d)
      (pPos : ChamberPath A d {toRatVec (Pi.single k 1)} σ₁ σ₂)
      (pNeg : ChamberPath A d {-toRatVec (Pi.single k 1)} σ₄ σ₃),
      Adjacent A d (Pi.single k 1) σ₁ σ₄ ∧
      Adjacent A d (Pi.single k 1) σ₂ σ₃ ∧
      (pathWalls pPos).Nodup ∧ (pathWalls pNeg).Nodup ∧
      a₀ ∈ pathWalls pPos ∧ a₀ ∈ pathWalls pNeg ∧
      (∀ b ∈ pathWalls pPos, b ≠ Pi.single k 1 ∧
        ∃ r : ℚ, 0 < r ∧ ∀ j ≠ k, (b j : ℚ) = r * (a₀ j : ℚ)) ∧
      (∀ b ∈ pathWalls pNeg, b ≠ Pi.single k 1 ∧
        ∃ r : ℚ, 0 < r ∧ ∀ j ≠ k, (b j : ℚ) = r * (a₀ j : ℚ)) := by
  classical
  set ek : I → ℕ := Pi.single k 1
  set v₀ : I → ℚ := toRatVec a₀
  set v₁ : I → ℚ := toRatVec ek
  have hv₁_pos : 0 < weightedDotQ d v₁ v₁ :=
    weightedDotQ_self_pos hd (toRatVec_ne_zero (hA ek hek).1)
  set c₀₁ : ℚ := weightedDotQ d v₀ v₁ / weightedDotQ d v₁ v₁
  set u₀ : I → ℚ := v₀ - c₀₁ • v₁
  have hu₀_v₁ : weightedDotQ d v₁ u₀ = 0 := by
    simp only [u₀, sub_eq_add_neg, weightedDotQ_add_right, weightedDotQ_neg_right,
      weightedDotQ_smul_right, c₀₁]
    rw [weightedDotQ_comm d v₁ v₀]
    field_simp [hv₁_pos.ne']
    ring
  have hu₀_ne : u₀ ≠ 0 := by
    simp only [u₀, sub_eq_add_neg, ← neg_smul]
    have h1 : (1 : ℚ) • v₀ + (-c₀₁) • v₁ ≠ 0 :=
      primVec_linear_comb_ne_zero (hA a₀ ha₀) (hA ek hek) hne (Or.inl one_ne_zero)
    simpa only [one_smul] using h1
  have hu₀_pos : 0 < weightedDotQ d u₀ u₀ := weightedDotQ_self_pos hd hu₀_ne
  have hu₀_v₀ : weightedDotQ d v₀ u₀ = weightedDotQ d u₀ u₀ := by
    have h : v₀ = u₀ + c₀₁ • v₁ := by simp [u₀]
    rw [h, weightedDotQ_add_left, weightedDotQ_smul_left, hu₀_v₁, mul_zero, add_zero]
  -- 2D Gram–Schmidt projection onto `kerTwoSubmodule d a₀ ek`
  let proj : (I → ℚ) → (I → ℚ) := fun w ↦
    w - (weightedDotQ d w v₁ / weightedDotQ d v₁ v₁) • v₁ -
      (weightedDotQ d w u₀ / weightedDotQ d u₀ u₀) • u₀
  have hproj_v₁ : ∀ w, weightedDotQ d v₁ (proj w) = 0 := fun w ↦ by
    simp only [proj, sub_eq_add_neg, weightedDotQ_add_right, weightedDotQ_neg_right,
      weightedDotQ_smul_right, hu₀_v₁, mul_zero, neg_zero, add_zero]
    rw [weightedDotQ_comm d v₁ w]
    field_simp [hv₁_pos.ne']
    ring
  have hproj_u₀ : ∀ w, weightedDotQ d u₀ (proj w) = 0 := fun w ↦ by
    simp only [proj, sub_eq_add_neg, weightedDotQ_add_right, weightedDotQ_neg_right,
      weightedDotQ_smul_right]
    rw [weightedDotQ_comm d u₀ v₁, hu₀_v₁, mul_zero, neg_zero, add_zero, weightedDotQ_comm d u₀ w]
    field_simp [hu₀_pos.ne']
    ring
  have hproj_mem : ∀ w, proj w ∈ kerTwoSubmodule d a₀ ek := fun w ↦ by
    refine ⟨?_, hproj_v₁ w⟩
    have h : v₀ = u₀ + c₀₁ • v₁ := by simp [u₀]
    change weightedDotQ d v₀ (proj w) = 0
    rw [h, weightedDotQ_add_left, weightedDotQ_smul_left, hproj_u₀ w, hproj_v₁ w]
    ring
  have hproj_dot : ∀ w, weightedDotQ d w (proj w) = weightedDotQ d (proj w) (proj w) := fun w ↦ by
    have hw : w = proj w + (weightedDotQ d w v₁ / weightedDotQ d v₁ v₁) • v₁ +
        (weightedDotQ d w u₀ / weightedDotQ d u₀ u₀) • u₀ := by
      ext j
      simp only [proj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    conv_lhs => arg 2; rw [hw]
    simp only [weightedDotQ_add_left, weightedDotQ_smul_left, hproj_v₁, hproj_u₀,
      mul_zero, add_zero]
  let S : Finset (I → ℚ) := (A.filter (fun b ↦ proj (toRatVec b) ≠ 0)).image toRatVec
  obtain ⟨q₀, hq₀_mem, hq₀_avoid⟩ := exists_avoid_linear_subspace (d := d)
    (kerTwoSubmodule d a₀ ek) S fun s hs ↦ by
      rcases Finset.mem_image.mp hs with ⟨b, hb, rfl⟩
      have hpne : proj (toRatVec b) ≠ 0 := (Finset.mem_filter.mp hb).2
      refine ⟨proj (toRatVec b), hproj_mem _, ?_⟩
      rw [hproj_dot]
      exact (weightedDotQ_self_pos hd hpne).ne'
  -- Every `b ∈ A \ {ek}` vanishing at `q₀` is proportional to `a₀` off `k` with `r > 0`
  have hspan_prop : ∀ b ∈ A, b ≠ ek → dotQ d b q₀ = 0 →
      0 < dotQ d b u₀ ∧ ∃ r : ℚ, 0 < r ∧ ∀ j ≠ k, (b j : ℚ) = r * (a₀ j : ℚ) := by
    intro b hb hbne hbq₀
    have hp0 : proj (toRatVec b) = 0 := by
      by_contra hpne
      have hmem : toRatVec b ∈ S :=
        Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hpne⟩, rfl⟩
      exact hq₀_avoid (toRatVec b) hmem hbq₀
    set α : ℚ := weightedDotQ d (toRatVec b) u₀ / weightedDotQ d u₀ u₀
    set β : ℚ := weightedDotQ d (toRatVec b) v₁ / weightedDotQ d v₁ v₁
    have hcomb : toRatVec b = β • v₁ + α • u₀ := by
      have hsub : toRatVec b - β • v₁ - α • u₀ = 0 := hp0
      ext j
      have hj := congr_fun hsub j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hcoord : ∀ j ≠ k, (b j : ℚ) = α * (a₀ j : ℚ) := by
      intro j hjk
      have hj := congr_fun hcomb j
      have hv1j : v₁ j = 0 := by simp [v₁, ek, hjk]
      simp only [toRatVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₀,
        Pi.sub_apply, hv1j, mul_zero, sub_zero, zero_add, v₀] at hj
      exact hj
    have hex_j : ∃ j ≠ k, b j ≠ 0 := by
      by_contra h
      push Not at h
      have hb_eq : 1 • b = b k • ek := by
        ext j
        by_cases hj : j = k
        · subst hj; simp [ek]
        · simp [ek, hj, h j hj]
      exact hbne (primVec_unique (hA b hb) (hA ek hek) le_rfl hb_eq).1
    obtain ⟨j, hjk, hbj⟩ := hex_j
    have hbj_pos : (0 : ℚ) < (b j : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hbj)
    have ha₀j_nn : (0 : ℚ) ≤ (a₀ j : ℚ) := Nat.cast_nonneg _
    have hα_pos : 0 < α := by
      have heq := hcoord j hjk
      by_contra hle; push Not at hle
      have : α * (a₀ j : ℚ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle ha₀j_nn
      linarith
    have hdot_pos : 0 < dotQ d b u₀ := by
      have hdot : dotQ d b u₀ = α * weightedDotQ d u₀ u₀ := by
        change weightedDotQ d (toRatVec b) u₀ = _
        simp only [α]
        field_simp [hu₀_pos.ne']
      rw [hdot]
      exact mul_pos hα_pos hu₀_pos
    exact ⟨hdot_pos, α, hα_pos, hcoord⟩
  -- Perturb `q₀` along `± u₀` inside `ek^⊥` to get wall points `q_pos` and `q_neg`
  set Ane : Finset (I → ℕ) := A.filter (fun b ↦ dotQ d b q₀ ≠ 0)
  obtain ⟨ε, hε, hbd⟩ := exists_small_pos_for_bounds Ane
    (fun b ↦ |dotQ d b q₀|) (fun b ↦ dotQ d b u₀)
    (fun b hb ↦ abs_pos.mpr (Finset.mem_filter.mp hb).2)
  set qPos : I → ℚ := q₀ + ε • u₀
  set qNeg : I → ℚ := q₀ - ε • u₀
  have hsame : ∀ b ∈ A, dotQ d b q₀ ≠ 0 →
      (0 < dotQ d b q₀ → 0 < dotQ d b qPos ∧ 0 < dotQ d b qNeg) ∧
      (dotQ d b q₀ < 0 → dotQ d b qPos < 0 ∧ dotQ d b qNeg < 0) := by
    intro b hb hne0
    have hbnd := hbd b (Finset.mem_filter.mpr ⟨hb, hne0⟩)
    have h1 : dotQ d b qPos = dotQ d b q₀ + ε * dotQ d b u₀ := by
      rw [dotQ_add_right, dotQ_smul_right]
    have h2 : dotQ d b qNeg = dotQ d b q₀ - ε * dotQ d b u₀ := by
      rw [dotQ_sub_right, dotQ_smul_right]
    have habs : |ε * dotQ d b u₀| < |dotQ d b q₀| := by
      rw [abs_mul, abs_of_pos hε]; exact hbnd
    have hlt := abs_lt.mp habs
    constructor
    · intro hpos; rw [abs_of_pos hpos] at hlt; constructor <;> linarith
    · intro hneg; rw [abs_of_neg hneg] at hlt; constructor <;> linarith
  have hqPos_ek : dotQ d ek qPos = 0 := by
    rw [dotQ_add_right, dotQ_smul_right, hq₀_mem.2, show dotQ d ek u₀ = 0 from hu₀_v₁]
    ring
  have hqNeg_ek : dotQ d ek qNeg = 0 := by
    rw [dotQ_sub_right, dotQ_smul_right, hq₀_mem.2, show dotQ d ek u₀ = 0 from hu₀_v₁]
    ring
  have hqPos_ne : ∀ b ∈ A, b ≠ ek → dotQ d b qPos ≠ 0 := by
    intro b hb hbne
    by_cases h0 : dotQ d b q₀ = 0
    · rw [dotQ_add_right, dotQ_smul_right, h0, zero_add]
      exact (mul_pos hε (hspan_prop b hb hbne h0).1).ne'
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · exact ((hsame b hb h0).2 hlt).1.ne
      · exact ((hsame b hb h0).1 hgt).1.ne'
  have hqNeg_ne : ∀ b ∈ A, b ≠ ek → dotQ d b qNeg ≠ 0 := by
    intro b hb hbne
    by_cases h0 : dotQ d b q₀ = 0
    · rw [dotQ_sub_right, dotQ_smul_right, h0, zero_sub]
      exact (neg_neg_of_pos (mul_pos hε (hspan_prop b hb hbne h0).1)).ne
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · exact ((hsame b hb h0).2 hlt).2.ne
      · exact ((hsame b hb h0).1 hgt).2.ne'
  obtain ⟨σ₁, σ₄, hadj14, _, _, hsig1⟩ := exists_adjacent_of_wall_point (C := ∅) hd hek
    (hA ek hek).1 (fun _ h ↦ absurd h (Finset.notMem_empty _)) hqPos_ek hqPos_ne
  obtain ⟨σ₂, σ₃, hadj23, _, _, hsig2⟩ := exists_adjacent_of_wall_point (C := ∅) hd hek
    (hA ek hek).1 (fun _ h ↦ absurd h (Finset.notMem_empty _)) hqNeg_ek hqNeg_ne
  have hInPos : ∀ σ : Chamber A d, σ.sign ek = true → InCone A d {v₁} σ := by
    intro σ hs
    obtain ⟨q, hq⟩ := exists_point_inChamber σ
    refine ⟨q, hq, fun c hc ↦ ?_⟩
    rw [Finset.mem_singleton.mp hc]
    have hqek := hq ek hek; rw [hs] at hqek; simp only [↓reduceIte] at hqek; exact hqek
  have hInNeg : ∀ σ : Chamber A d, σ.sign ek = false → InCone A d {-v₁} σ := by
    intro σ hs
    obtain ⟨q, hq⟩ := exists_point_inChamber σ
    refine ⟨q, hq, fun c hc ↦ ?_⟩
    rw [Finset.mem_singleton.mp hc, weightedDotQ_neg_left]
    have hqek := hq ek hek; rw [hs] at hqek
    simp only [Bool.false_eq_true, ↓reduceIte] at hqek
    exact neg_pos.mpr hqek
  obtain ⟨pPos, hndPos, hmemPos⟩ :=
    exists_chamberPath_inCone hd hA (hInPos σ₁ hadj14.2.1) (hInPos σ₂ hadj23.2.1)
  obtain ⟨pNeg, hndNeg, hmemNeg⟩ :=
    exists_chamberPath_inCone hd hA (hInNeg σ₄ hadj14.2.2.1) (hInNeg σ₃ hadj23.2.2.1)
  have hdiff_iff : ∀ b ∈ A, (σ₁.sign b ≠ σ₂.sign b) ↔ (b ≠ ek ∧ dotQ d b q₀ = 0) := by
    intro b hb
    constructor
    · intro hsig_ne
      have hbne : b ≠ ek := fun heq ↦ hsig_ne (by rw [heq, hadj14.2.1, hadj23.2.1])
      refine ⟨hbne, ?_⟩
      by_contra h0
      rw [hsig1 b hb hbne, hsig2 b hb hbne] at hsig_ne
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · have h := (hsame b hb h0).2 hlt
        exact hsig_ne (by simp [not_lt.mpr h.1.le, not_lt.mpr h.2.le])
      · have h := (hsame b hb h0).1 hgt
        exact hsig_ne (by simp [h.1, h.2])
    · rintro ⟨hbne, h0⟩
      rw [hsig1 b hb hbne, hsig2 b hb hbne, dotQ_add_right, dotQ_sub_right, dotQ_smul_right,
        h0, zero_add, zero_sub]
      have hpos : 0 < ε * dotQ d b u₀ := mul_pos hε (hspan_prop b hb hbne h0).1
      simp [hpos, not_lt.mpr (neg_neg_of_pos hpos).le]
  have hdiff_neg_iff : ∀ b ∈ A, (σ₄.sign b ≠ σ₃.sign b) ↔ (b ≠ ek ∧ dotQ d b q₀ = 0) := by
    intro b hb
    by_cases hbne : b = ek
    · subst hbne; simp [hadj14.2.2.1, hadj23.2.2.1]
    · rw [← hadj14.2.2.2 b hb hbne, ← hadj23.2.2.2 b hb hbne]
      exact hdiff_iff b hb
  refine ⟨σ₁, σ₂, σ₃, σ₄, pPos, pNeg, hadj14, hadj23, hndPos, hndNeg, ?_, ?_, ?_, ?_⟩
  · exact (hmemPos a₀).mpr ⟨ha₀, (hdiff_iff a₀ ha₀).mpr ⟨hne, hq₀_mem.1⟩⟩
  · exact (hmemNeg a₀).mpr ⟨ha₀, (hdiff_neg_iff a₀ ha₀).mpr ⟨hne, hq₀_mem.1⟩⟩
  · intro b hb
    obtain ⟨hbA, hne_sig⟩ := (hmemPos b).mp hb
    obtain ⟨hbne, h0⟩ := (hdiff_iff b hbA).mp hne_sig
    exact ⟨hbne, (hspan_prop b hbA hbne h0).2⟩
  · intro b hb
    obtain ⟨hbA, hne_sig⟩ := (hmemNeg b).mp hb
    obtain ⟨hbne, h0⟩ := (hdiff_neg_iff b hbA).mp hne_sig
    exact ⟨hbne, (hspan_prop b hbA hbne h0).2⟩

/-- Non-vacuity witness: on the rank-2 skew-symmetric type-$A_2$ exchange matrix, there exists a
`NearNeg` chamber pair `(σ₁, σ₂)` across `e_0` in `primVecs (Fin 2) 1` with `σ₁ ≠ σ₂`. -/
theorem exists_nearNeg_rank2 :
    ∃ (B₀ : Matrix (Fin 2) (Fin 2) ℤ) (σ₁ σ₂ : Chamber (primVecs (Fin 2) 1) (fun _ ↦ 1)),
      B₀.IsSkewSymmetrizer (fun _ ↦ 1) ∧
      NearNeg (primVecs (Fin 2) 1) (fun _ ↦ 1) B₀ (Pi.single 0 1) σ₁ σ₂ ∧ σ₁ ≠ σ₂ := by
  let B₀ : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  have hB₀ : B₀.IsSkewSymmetrizer (fun _ ↦ 1) :=
    ⟨fun _ ↦ zero_lt_one, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B₀]⟩
  have hA : ∀ a ∈ primVecs (Fin 2) 1, IsPrimVec a := fun _ ha ↦ (mem_primVecs.mp ha).2
  have ha₀ : (Pi.single 0 1 : Fin 2 → ℕ) ∈ primVecs (Fin 2) 1 := single_mem_primVecs le_rfl 0
  obtain ⟨σ₁, σ₂, hnn⟩ := exists_nearNeg hB₀ hA ha₀
  refine ⟨B₀, σ₁, σ₂, hB₀, hnn, fun h ↦ ?_⟩
  have hs := congrArg (fun σ : Chamber (primVecs (Fin 2) 1) (fun _ ↦ 1) ↦ σ.sign (Pi.single 0 1)) h
  rw [hnn.1.2.1, hnn.1.2.2.1] at hs
  exact Bool.noConfusion hs

end WallNeighborhoodSection

end TauCeti
