module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic
public import PaperLib.LinearAlgebra.LinearSet.BlockingSet
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Data.Set.DoubleCounting

/-!
# Projective Plane Blocking Sets, Linear-Form Duality, and Bruen's Bound

This module develops trivial and nontrivial projective blocking sets in projective planes
$\mathbb{P}_K(V)$ ($\dim_K V = 3$), linear-form duality and $\mathrm{GL}_3(K)$-transitivity on
incident point--line pairs in $\mathbb{P}_K(K^3)$, finite projective plane incidence and
double-counting identities, and **Bruen's Theorem (1971)** establishing the universal lower bound
$|B| \ge q + \sqrt{q} + 1$ for every nontrivial blocking set $B \subseteq \mathrm{PG}(2, q)$.

## Main declarations

* `PaperLib.Projectivization.IsTrivialBlockingSet`,
  `PaperLib.Projectivization.IsNontrivialBlockingSet`,
  `PaperLib.Projectivization.isTrivialBlockingSet_iff_exists_line`,
  `PaperLib.Projectivization.isTrivialBlockingSet_semilinearMapEquiv_image_iff`,
  `PaperLib.Projectivization.isNontrivialBlockingSet_semilinearMapEquiv_image_iff`: trivial and
  nontrivial blocking sets with semilinear invariance.
* `PaperLib.Projectivization.exists_linearForm_projectiveZeroSet_eq`,
  `PaperLib.Projectivization.exists_line_eq_projectiveZeroSet_of_linearForm`,
  `PaperLib.Projectivization.exists_linearEquiv_line_point`: correspondence between projective
  lines in $\mathbb{P}_K(K^3)$ and nonzero homogeneous linear forms, and transitivity on incident
  point--line pairs.
* `PaperLib.Projectivization.planeLines`, `PaperLib.Projectivization.ncard_univ_plane_eq`,
  `PaperLib.Projectivization.ncard_planeLines_eq`,
  `PaperLib.Projectivization.ncard_line_eq_add_one`,
  `PaperLib.Projectivization.sum_ncard_line_inter_eq`,
  `PaperLib.Projectivization.sum_ncard_line_inter_mul_sub_one_eq`: finite projective plane
  incidence and double-counting identities.
* `PaperLib.Projectivization.ncard_inter_le_sub_of_isNontrivialBlockingSet`,
  `PaperLib.Projectivization.natCard_add_one_le_ncard_of_isNontrivialBlockingSet`,
  `PaperLib.Projectivization.natCard_le_sq_of_isNontrivialBlockingSet`,
  `PaperLib.Projectivization.bruen_ncard_ge`: **Bruen's Theorem (1971)** in integer and real forms.
* `PaperLib.Projectivization.exists_isNontrivialBlockingSet_zmod_three`,
  `PaperLib.Projectivization.not_isNontrivialBlockingSet_zmod_two`: concrete positive and negative
  witnesses in $\mathrm{PG}(2, 3)$ and $\mathrm{PG}(2, 2)$.
-/

public section

open scoped LinearAlgebra.Projectivization
open MvPolynomial
open _root_.Projectivization hiding Subspace

namespace PaperLib.Projectivization

/-! ### 1. Trivial and Nontrivial Blocking Sets -/

section TrivialAndNontrivial

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

private lemma finrank_semilinearEquiv_eq {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) :
    Module.finrank K V = Module.finrank L W := by
  have hbij : Function.Bijective σ :=
    ⟨Function.LeftInverse.injective (g := τ)
        fun _ ↦ RingHomInvPair.comp_apply_eq₂ (σ := τ) (σ' := σ),
      Function.RightInverse.surjective (g := τ)
        fun _ ↦ RingHomInvPair.comp_apply_eq₂ (σ := σ) (σ' := τ)⟩
  have hr := lift_rank_eq_of_equiv_equiv σ e.toAddEquiv hbij (fun r m ↦ e.map_smulₛₗ r m)
  simpa [Module.finrank] using congrArg Cardinal.toNat hr

/-- A subset `B ⊆ ℙ K V` is a *trivial blocking set* if it is a `2`-blocking set containing all
points of some projective line (`Module.finrank K L.submodule = 2`). -/
def IsTrivialBlockingSet (B : Set (ℙ K V)) : Prop :=
  IsBlockingSet 2 B ∧
    ∃ M : Projectivization.Subspace K V, Module.finrank K M.submodule = 2 ∧ (M : Set (ℙ K V)) ⊆ B

/-- Definitional unfolding of `PaperLib.Projectivization.IsTrivialBlockingSet`. -/
theorem isTrivialBlockingSet_def (B : Set (ℙ K V)) :
    IsTrivialBlockingSet B =
      (IsBlockingSet 2 B ∧
        ∃ M : Projectivization.Subspace K V,
          Module.finrank K M.submodule = 2 ∧ (M : Set (ℙ K V)) ⊆ B) := by
  rfl

/-- Characterization of `PaperLib.Projectivization.IsTrivialBlockingSet`. -/
@[grind =]
theorem isTrivialBlockingSet_iff {B : Set (ℙ K V)} :
    IsTrivialBlockingSet B ↔
      IsBlockingSet 2 B ∧
        ∃ M : Projectivization.Subspace K V,
          Module.finrank K M.submodule = 2 ∧ (M : Set (ℙ K V)) ⊆ B := by
  rfl

/-- A subset `B ⊆ ℙ K V` is a *nontrivial blocking set* if it is a `2`-blocking set and is not a
trivial blocking set. -/
def IsNontrivialBlockingSet (B : Set (ℙ K V)) : Prop :=
  IsBlockingSet 2 B ∧ ¬ IsTrivialBlockingSet B

/-- Definitional unfolding of `PaperLib.Projectivization.IsNontrivialBlockingSet`. -/
theorem isNontrivialBlockingSet_def (B : Set (ℙ K V)) :
    IsNontrivialBlockingSet B = (IsBlockingSet 2 B ∧ ¬ IsTrivialBlockingSet B) := by
  rfl

/-- Characterization of `PaperLib.Projectivization.IsNontrivialBlockingSet`. -/
@[grind =]
theorem isNontrivialBlockingSet_iff {B : Set (ℙ K V)} :
    IsNontrivialBlockingSet B ↔
      IsBlockingSet 2 B ∧
        ∀ M : Projectivization.Subspace K V,
          Module.finrank K M.submodule = 2 → ¬ (M : Set (ℙ K V)) ⊆ B := by
  simp only [isNontrivialBlockingSet_def, isTrivialBlockingSet_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun M hM hsub ↦ h2 ⟨h1, M, hM, hsub⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, M, hM, hsub⟩ ↦ h2 M hM hsub⟩⟩

/-- Every nontrivial blocking set is in particular a `2`-blocking set. -/
theorem IsNontrivialBlockingSet.isBlockingSet {B : Set (ℙ K V)}
    (hB : IsNontrivialBlockingSet B) : IsBlockingSet 2 B := by
  exact hB.1

/-- No projective line is contained in a nontrivial blocking set. -/
theorem IsNontrivialBlockingSet.not_subset_line {B : Set (ℙ K V)}
    (hB : IsNontrivialBlockingSet B) {M : Projectivization.Subspace K V}
    (hM : Module.finrank K M.submodule = 2) :
    ¬ (M : Set (ℙ K V)) ⊆ B :=
  (isNontrivialBlockingSet_iff.mp hB).2 M hM

/-- In a projective plane (`Module.finrank K V = 3`), `B` is a trivial blocking set iff it
contains some projective line. -/
theorem isTrivialBlockingSet_iff_exists_line
    (hV : Module.finrank K V = 3) {B : Set (ℙ K V)} :
    IsTrivialBlockingSet B ↔
      ∃ M : Projectivization.Subspace K V,
        Module.finrank K M.submodule = 2 ∧ (M : Set (ℙ K V)) ⊆ B := by
  have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hV
  refine ⟨fun h ↦ h.2, fun ⟨M, hM, hMB⟩ ↦ ⟨?_, M, hM, hMB⟩⟩
  exact (isBlockingSet_subspace_of_le (k := 2) (T := M) (by omega)).mono hMB

/-- Semilinear projective equivalences preserve and reflect `IsTrivialBlockingSet`. -/
theorem isTrivialBlockingSet_semilinearMapEquiv_image_iff {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) {B : Set (ℙ K V)} :
    IsTrivialBlockingSet (semilinearMapEquiv e '' B) ↔ IsTrivialBlockingSet B := by
  have he_blk : IsBlockingSet 2 (semilinearMapEquiv e '' B) ↔ IsBlockingSet 2 B :=
    isBlockingSet_semilinearMapEquiv_image_iff e
  have he_line :
      (∃ M' : Projectivization.Subspace L W, Module.finrank L M'.submodule = 2 ∧
          (M' : Set (ℙ L W)) ⊆ semilinearMapEquiv e '' B) ↔
        (∃ M : Projectivization.Subspace K V,
          Module.finrank K M.submodule = 2 ∧ (M : Set (ℙ K V)) ⊆ B) := by
    constructor
    · rintro ⟨M', hM', hsub⟩
      let M : Projectivization.Subspace K V :=
        Projectivization.Subspace.comap e.toLinearMap e.injective M'
      have hM : Module.finrank K M.submodule = 2 := by
        rw [Projectivization.Subspace.submodule_comap]
        have hmap : M'.submodule.comap e.toLinearMap = M'.submodule.map e.symm.toLinearMap := by
          ext v; simp only [Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_coe]
          exact ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩,
            fun ⟨w, hw, hwv⟩ ↦ by rw [← hwv, e.apply_symm_apply]; exact hw⟩
        rw [hmap]
        exact (finrank_semilinearEquiv_eq (e.symm.submoduleMap M'.submodule)).symm.trans hM'
      refine ⟨M, hM, fun p hp ↦ ?_⟩
      have hp' : semilinearMapEquiv e p ∈ (M' : Set (ℙ L W)) :=
        (Projectivization.Subspace.mem_comap_iff e.toLinearMap e.injective M').mp hp
      exact (semilinearMapEquiv e).injective.mem_set_image.mp (hsub hp')
    · rintro ⟨M, hM, hsub⟩
      let M' : Projectivization.Subspace L W :=
        Projectivization.Subspace.map e.toLinearMap e.injective M
      have hM' : Module.finrank L M'.submodule = 2 := by
        rw [Projectivization.Subspace.submodule_map]
        exact (finrank_semilinearEquiv_eq (e.submoduleMap M.submodule)).symm.trans hM
      refine ⟨M', hM', fun q hq ↦ ?_⟩
      rw [SetLike.mem_coe, Projectivization.Subspace.mem_map_iff] at hq
      obtain ⟨p, hpM, rfl⟩ := hq
      exact ⟨p, hsub hpM, rfl⟩
  rw [isTrivialBlockingSet_iff, isTrivialBlockingSet_iff, he_blk, he_line]

/-- Linear projective equivalences preserve and reflect `IsTrivialBlockingSet`. -/
theorem isTrivialBlockingSet_mapEquiv_image_iff {V' : Type*} [AddCommGroup V'] [Module K V']
    (e : V ≃ₗ[K] V') {B : Set (ℙ K V)} :
    IsTrivialBlockingSet (mapEquiv e '' B) ↔ IsTrivialBlockingSet B :=
  isTrivialBlockingSet_semilinearMapEquiv_image_iff e

/-- Semilinear projective equivalences preserve and reflect `IsNontrivialBlockingSet`. -/
theorem isNontrivialBlockingSet_semilinearMapEquiv_image_iff {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) {B : Set (ℙ K V)} :
    IsNontrivialBlockingSet (semilinearMapEquiv e '' B) ↔ IsNontrivialBlockingSet B := by
  rw [isNontrivialBlockingSet_def, isNontrivialBlockingSet_def,
    isBlockingSet_semilinearMapEquiv_image_iff e,
    isTrivialBlockingSet_semilinearMapEquiv_image_iff e]

/-- Linear projective equivalences preserve and reflect `IsNontrivialBlockingSet`. -/
theorem isNontrivialBlockingSet_mapEquiv_image_iff {V' : Type*} [AddCommGroup V'] [Module K V']
    (e : V ≃ₗ[K] V') {B : Set (ℙ K V)} :
    IsNontrivialBlockingSet (mapEquiv e '' B) ↔ IsNontrivialBlockingSet B :=
  isNontrivialBlockingSet_semilinearMapEquiv_image_iff e

end TrivialAndNontrivial

/-! ### 2. Linear-Form Duality and Point–Line Transitivity in `ℙ K (Fin 3 → K)` -/

section LinearFormDuality

variable {K : Type*} [Field K]

/-- Every projective line `L : Subspace K (Fin 3 → K)` (`Module.finrank K L.submodule = 2`) is
cut out by a nonzero homogeneous linear form `ℓ : MvPolynomial (Fin 3) K` of degree `1`. -/
theorem exists_linearForm_projectiveZeroSet_eq (L : Projectivization.Subspace K (Fin 3 → K))
    (hL : Module.finrank K L.submodule = 2) :
    ∃ ℓ : MvPolynomial (Fin 3) K,
      ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 ∧ ℓ.projectiveZeroSet K = (L : Set (ℙ K (Fin 3 → K))) := by
  have hdual_dim : Module.finrank K L.dualAnnihilator.submodule = 1 := by
    have h := Projectivization.Subspace.finrank_submodule_add_finrank_dualAnnihilator L
    rw [Module.finrank_fin_fun, hL] at h
    omega
  have hne_bot : L.dualAnnihilator.submodule ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdual_dim
    omega
  obtain ⟨φ, hφmem, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let ℓ : MvPolynomial (Fin 3) K := ∑ i : Fin 3, C (φ (Pi.single i 1)) * X i
  have hℓ_hom : ℓ.IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X (φ (Pi.single i 1)) i
  have hℓ_eval (v : Fin 3 → K) : eval v ℓ = φ v := by
    have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    simp only [ℓ, map_sum, map_mul, eval_C, eval_X, map_smul, smul_eq_mul, mul_comm]
  have hℓ0 : ℓ ≠ 0 := fun h0 ↦ hφ0 <| LinearMap.ext fun v ↦ by
    have hev := congrArg (eval v) h0
    rw [hℓ_eval v, map_zero] at hev
    exact hev
  have hφ_ker : LinearMap.ker φ = L.submodule := by
    have hle : L.submodule ≤ LinearMap.ker φ := fun v hv ↦ by
      rw [LinearMap.mem_ker]
      have hφ_ann : φ ∈ Submodule.dualAnnihilator L.submodule := by
        simpa [Projectivization.Subspace.submodule_dualAnnihilator] using hφmem
      exact (Submodule.mem_dualAnnihilator φ).mp hφ_ann v hv
    have hker_dim : Module.finrank K (LinearMap.ker φ) = 2 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      have htop : LinearMap.range φ = ⊤ :=
        Submodule.eq_top_of_finrank_eq <| le_antisymm (Submodule.finrank_le _) <| by
          obtain ⟨v, hv⟩ : ∃ v, φ v ≠ 0 := by
            by_contra! hall; exact hφ0 (LinearMap.ext hall)
          have h1 : 1 ≤ Module.finrank K (LinearMap.range φ) := by
            rw [Submodule.one_le_finrank_iff]
            exact fun hbot ↦ hv ((Submodule.eq_bot_iff _).mp hbot (φ v) ⟨v, rfl⟩)
          rwa [Module.finrank_self]
      rw [htop, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hle (hL.trans hker_dim.symm)).symm
  refine ⟨ℓ, hℓ_hom, hℓ0, ?_⟩
  ext p
  induction p using ind with | h v hv =>
  rw [hℓ_hom.mem_projectiveZeroSet_mk_iff hv, SetLike.mem_coe,
    ← Projectivization.Subspace.mem_submodule_iff L hv, ← hφ_ker, LinearMap.mem_ker, aeval_eq_eval,
    hℓ_eval]

/-- Every nonzero homogeneous linear form `ℓ : MvPolynomial (Fin 3) K` of degree `1` cuts out a
projective line `L : Projectivization.Subspace K (Fin 3 → K)` with
`Module.finrank K L.submodule = 2`. -/
theorem exists_line_eq_projectiveZeroSet_of_linearForm {ℓ : MvPolynomial (Fin 3) K}
    (hℓ : ℓ.IsHomogeneous 1) (hℓ0 : ℓ ≠ 0) :
    ∃ L : Projectivization.Subspace K (Fin 3 → K),
      Module.finrank K L.submodule = 2 ∧ (L : Set (ℙ K (Fin 3 → K))) = ℓ.projectiveZeroSet K := by
  let a : Fin 3 → K := fun i ↦ ℓ.coeff (Finsupp.single i 1)
  have hℓ_eq : ℓ = ∑ i : Fin 3, C (a i) * X i := by
    ext m
    rw [coeff_sum]
    simp_rw [coeff_C_mul, coeff_X]
    by_cases hm : m.degree = 1
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 3, m = Finsupp.single i 1 := by
        have hsum : ∑ j : Fin 3, m j = 1 := by simpa [Finsupp.degree_eq_sum] using hm
        have hex : ∃ i : Fin 3, m i = 1 := by
          by_contra! hall
          have h01 : ∀ j : Fin 3, m j = 0 ∨ 2 ≤ m j := fun j ↦ by
            have := hall j; omega
          have : ∑ j : Fin 3, m j = 0 := Finset.sum_eq_zero fun j _ ↦ by
            rcases h01 j with hj | hj
            · exact hj
            · have hle := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (m x)) (Finset.mem_univ j)
              omega
          omega
        obtain ⟨i, hi⟩ := hex
        refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
        by_cases hji : j = i
        · subst hji; simp [hi]
        · have hsum' : m j + m i ≤ ∑ x : Fin 3, m x := by
            have hsub : ({j, i} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
            have hle : ∑ x ∈ ({j, i} : Finset (Fin 3)), m x ≤ ∑ x : Fin 3, m x :=
              Finset.sum_le_sum_of_subset hsub
            simpa [Finset.sum_pair hji] using hle
          have hmj0 : m j = 0 := by omega
          simp [hji, hmj0]
      rw [Finset.sum_eq_single i]
      · simp [a]
      · intro j _ hji
        have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun heq ↦
          hji (by simpa [hji.symm] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f j) heq)
        simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [hℓ.coeff_eq_zero hm]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : Finsupp.single i 1 ≠ m := fun heq ↦ hm (by simp [← heq])
      simp [hne]
  let φ : (Fin 3 → K) →ₗ[K] K :=
    { toFun := fun v ↦ eval v ℓ
      map_add' := fun u v ↦ by simp [hℓ_eq, map_sum, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [hℓ_eq, map_sum, mul_left_comm, Finset.mul_sum] }
  have hφ0 : φ ≠ 0 := fun h0 ↦ hℓ0 <| by
    rw [hℓ_eq]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : φ (Pi.single i 1) = 0 := LinearMap.congr_fun h0 _
    have hai : a i = 0 := by
      simpa [φ, hℓ_eq, Pi.single_apply] using hi
    simp [hai]
  have hker_dim : Module.finrank K (LinearMap.ker φ) = 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have htop : LinearMap.range φ = ⊤ :=
      Submodule.eq_top_of_finrank_eq <| le_antisymm (Submodule.finrank_le _) <| by
        obtain ⟨v, hv⟩ : ∃ v, φ v ≠ 0 := by by_contra! hall; exact hφ0 (LinearMap.ext hall)
        have h1 : 1 ≤ Module.finrank K (LinearMap.range φ) := by
          rw [Submodule.one_le_finrank_iff]
          exact fun hbot ↦ hv ((Submodule.eq_bot_iff _).mp hbot (φ v) ⟨v, rfl⟩)
        rwa [Module.finrank_self]
    rw [htop, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
    omega
  refine ⟨(LinearMap.ker φ).projectivization, by
    rw [Projectivization.Subspace.submodule.apply_symm_apply, hker_dim], ?_⟩
  ext p
  induction p using ind with | h v hv =>
  rw [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker,
    hℓ.mem_projectiveZeroSet_mk_iff hv, aeval_eq_eval]
  rfl

/-- Projective transitivity on incident point--line pairs in `ℙ K (Fin 3 → K)`: given any line
`L` (`Module.finrank K L.submodule = 2`) and point `p ∈ L`, there exists `e : (Fin 3 → K) ≃ₗ[K] _`
sending `p ↦ [0 : 1 : 0]` and `L ↦ {x₂ = 0}`. -/
theorem exists_linearEquiv_line_point {L : Projectivization.Subspace K (Fin 3 → K)}
    (hL : Module.finrank K L.submodule = 2) {p : ℙ K (Fin 3 → K)} (hp : p ∈ L) :
    ∃ e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K),
      mapEquiv e p = mk K ![0, 1, 0] (by intro h; simpa using congrFun h 1) ∧
      (Projectivization.Subspace.map e.toLinearMap e.injective L : Set (ℙ K (Fin 3 → K))) =
        (X (2 : Fin 3) : MvPolynomial (Fin 3) K).projectiveZeroSet K := by
  have hp_sub : p.submodule ≤ L.submodule :=
    (Submodule.mem_projectivization_iff_submodule_le L.submodule p).mp
      (by simpa [Projectivization.Subspace.submodule.symm_apply_apply] using hp)
  have hu1_in_p : p.rep ∈ p.submodule := by
    rw [submodule_eq p]
    exact Submodule.mem_span_singleton_self p.rep
  let u1 : Fin 3 → K := p.rep
  have hu1_in : u1 ∈ L.submodule := hp_sub hu1_in_p
  obtain ⟨u0, hu0_in, hu0_not⟩ :
      ∃ u0 : Fin 3 → K, u0 ∈ L.submodule ∧ u0 ∉ p.submodule := by
    by_contra! hall
    have hle : L.submodule ≤ p.submodule := hall
    have hfin := Submodule.finrank_mono hle
    rw [hL, p.finrank_submodule] at hfin
    omega
  have hli_u01 : LinearIndependent K ![u0, u1] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc0 : c 0 = 0 := by
      by_contra hc0_ne
      have hu0_mem : u0 ∈ p.submodule := by
        have hsum : c 0 • u0 + c 1 • u1 = 0 := by simpa [Fin.sum_univ_two] using hc
        have heq : u0 = (-(c 0)⁻¹ * c 1) • u1 := by
          have h1 : c 0 • u0 = -(c 1 • u1) := eq_neg_of_add_eq_zero_left hsum
          calc u0 = (c 0)⁻¹ • (c 0 • u0) := (inv_smul_smul₀ hc0_ne u0).symm
            _ = (c 0)⁻¹ • (-(c 1 • u1)) := by rw [h1]
            _ = (-(c 0)⁻¹ * c 1) • u1 := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
        rw [heq]
        exact p.submodule.smul_mem _ hu1_in_p
      exact hu0_not hu0_mem
    have h1 : c 1 • u1 = 0 := by simpa [Fin.sum_univ_two, hc0] using hc
    have hc1 : c 1 = 0 := (smul_eq_zero.mp h1).resolve_right p.rep_ne_zero
    fin_cases i
    · exact hc0
    · exact hc1
  have hspan_u01 : Submodule.span K (Set.range ![u0, u1]) = L.submodule := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hu0_in
      · exact hu1_in
    · rw [finrank_span_eq_card hli_u01, Fintype.card_fin, hL]
  obtain ⟨u2, hu2⟩ : ∃ u2 : Fin 3 → K, u2 ∉ L.submodule := by
    by_contra! hall
    have htop : L.submodule = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
    have hfin := congrArg (fun S : Submodule K (Fin 3 → K) ↦ Module.finrank K S) htop
    rw [hL, finrank_top, Module.finrank_fin_fun] at hfin
    omega
  have hli3 : LinearIndependent K ![u0, u1, u2] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : (c 0 • u0 + c 1 • u1) + c 2 • u2 = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hc2 : c 2 = 0 := by
      by_contra hc2_0
      have hu2_in : u2 ∈ L.submodule := by
        have heq : u2 = (-(c 2)⁻¹ * c 0) • u0 + (-(c 2)⁻¹ * c 1) • u1 := by
          have h1 : c 2 • u2 = -(c 0 • u0 + c 1 • u1) := eq_neg_of_add_eq_zero_right hsum
          calc u2 = (c 2)⁻¹ • (c 2 • u2) := (inv_smul_smul₀ hc2_0 u2).symm
            _ = (c 2)⁻¹ • (-(c 0 • u0 + c 1 • u1)) := by rw [h1]
            _ = (-(c 2)⁻¹ * c 0) • u0 + (-(c 2)⁻¹ * c 1) • u1 := by
              rw [smul_neg, smul_add, smul_smul, smul_smul]; module
        rw [heq]
        exact L.submodule.add_mem (L.submodule.smul_mem _ hu0_in)
          (L.submodule.smul_mem _ hu1_in)
      exact hu2 hu2_in
    have h01 : c 0 • u0 + c 1 • u1 = 0 := by simpa [hc2] using hsum
    have hc01 := Fintype.linearIndependent_iff.mp hli_u01 ![c 0, c 1]
      (by simpa [Fin.sum_univ_two] using h01)
    fin_cases i
    · exact hc01 0
    · exact hc01 1
    · exact hc2
  let B : Module.Basis (Fin 3) K (Fin 3 → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli3 (by simp)
  let e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := B.equivFun
  have hB0 : B 0 = u0 := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli3 _) 0
  have hB1 : B 1 = u1 := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli3 _) 1
  have he_u0 : e u0 = ![1, 0, 0] := by
    rw [← hB0]; ext i; fin_cases i <;> simp [e]
  have he_u1 : e u1 = ![0, 1, 0] := by
    rw [← hB1]; ext i; fin_cases i <;> simp [e]
  refine ⟨e, ?_, ?_⟩
  · conv_lhs => rw [← p.mk_rep, mapEquiv_mk]
    change mk K (e u1) _ = _
    refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, ?_⟩
    simp [he_u1]
  · ext q
    induction q using ind with | h w hw =>
    rw [SetLike.mem_coe, Projectivization.Subspace.mem_map_iff,
      (isHomogeneous_X K (2 : Fin 3)).mem_projectiveZeroSet_mk_iff hw, aeval_X]
    constructor
    · rintro ⟨q', hq', hqq'⟩
      have hrep_in : q'.rep ∈ L.submodule :=
        (Projectivization.Subspace.mem_submodule_iff L q'.rep_ne_zero).mpr
          (by simpa [q'.mk_rep] using hq')
      rw [← hspan_u01, Submodule.mem_span_range_iff_exists_fun] at hrep_in
      obtain ⟨α, hα⟩ := hrep_in
      have hα_eval : e q'.rep = α 0 • ![1, 0, 0] + α 1 • ![0, 1, 0] := by
        rw [← hα, Fin.sum_univ_two, map_add, map_smul, map_smul]
        simp [he_u0, he_u1]
      have hmk : map e.toLinearMap e.injective q' =
          mk K (e q'.rep) (map_zero e ▸ e.injective.ne q'.rep_ne_zero) := by
        conv_lhs => rw [← q'.mk_rep, map_mk]
        rfl
      obtain ⟨d, hd⟩ := (mk_eq_mk_iff' K _ _ _ _).mp (hqq'.symm.trans hmk)
      have h2 := congrFun hd 2
      have hq2 : (e q'.rep) 2 = 0 := by simp [hα_eval]
      rw [Pi.smul_apply, smul_eq_mul, hq2, mul_zero] at h2
      exact h2.symm
    · intro hw2
      have he_span : e (w 0 • u0 + w 1 • u1) = w := by
        rw [map_add, map_smul, map_smul, he_u0, he_u1]
        ext i; fin_cases i <;> simp [hw2]
      have he_symm : e.symm w = w 0 • u0 + w 1 • u1 :=
        e.symm_apply_eq.mpr he_span.symm
      have hinv_in : e.symm w ∈ L.submodule := by
        rw [he_symm]
        exact L.submodule.add_mem (L.submodule.smul_mem _ hu0_in)
          (L.submodule.smul_mem _ hu1_in)
      have hew_ne : e.symm w ≠ 0 := map_zero e.symm ▸ e.symm.injective.ne hw
      refine ⟨mk K (e.symm w) hew_ne,
        (Projectivization.Subspace.mem_submodule_iff L hew_ne).mp hinv_in, ?_⟩
      rw [map_mk]
      exact (mk_eq_mk_iff' K _ _ _ hw).mpr ⟨1, by simp⟩

end LinearFormDuality

/-! ### 3. Finite Projective Plane Incidence and Double Counting -/

section PlaneLines

/-- The set of all projective lines (`Module.finrank K L.submodule = 2`) in `ℙ K V`. -/
def planeLines (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] :
    Set (Projectivization.Subspace K V) :=
  {L : Projectivization.Subspace K V | Module.finrank K L.submodule = 2}

/-- Definitional unfolding of `PaperLib.Projectivization.planeLines`. -/
theorem planeLines_def {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] :
    planeLines K V = {L : Projectivization.Subspace K V | Module.finrank K L.submodule = 2} := by
  rfl

/-- Membership criterion for `PaperLib.Projectivization.planeLines`. -/
@[simp, grind =]
theorem mem_planeLines_iff {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {L : Projectivization.Subspace K V} :
    L ∈ planeLines K V ↔ Module.finrank K L.submodule = 2 := by
  rfl

private lemma finiteDimensional_of_finrank_three {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : Module.finrank K V = 3) : FiniteDimensional K V :=
  Module.finite_of_finrank_eq_succ hV

end PlaneLines

section PlaneIncidence

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]

private lemma finite_projectivization_of_finite [FiniteDimensional K V] : Finite (ℙ K V) := by
  have : Finite V := Module.finite_of_finite K; infer_instance

private lemma finite_subspace_of_finite [FiniteDimensional K V] :
    Finite (Projectivization.Subspace K V) := by
  have : Finite (ℙ K V) := finite_projectivization_of_finite
  exact Finite.of_injective
    (fun L : Projectivization.Subspace K V ↦ (L : Set (ℙ K V))) SetLike.coe_injective

variable (hV : Module.finrank K V = 3)
include hV

/-- The set of all projective lines in a finite projective plane `ℙ K V` is finite. -/
theorem planeLines_finite : (planeLines K V).Finite := by
  have : FiniteDimensional K V := finiteDimensional_of_finrank_three hV
  have : Finite (Projectivization.Subspace K V) := finite_subspace_of_finite
  exact Set.toFinite (planeLines K V)

/-- Total number of points in a finite projective plane `ℙ K V` (`dim_K V = 3`): `q^2 + q + 1`. -/
theorem ncard_univ_plane_eq :
    (Set.univ : Set (ℙ K V)).ncard = Nat.card K ^ 2 + Nat.card K + 1 := by
  have : FiniteDimensional K V := finiteDimensional_of_finrank_three hV
  rw [ncard_univ_eq_qSum, hV, qSum_succ, qSum_succ, qSum_one, pow_one]
  ring

/-- Total number of projective lines in a finite projective plane `ℙ K V`: `q^2 + q + 1`. -/
theorem ncard_planeLines_eq :
    (planeLines K V).ncard = Nat.card K ^ 2 + Nat.card K + 1 := by
  have : FiniteDimensional K V := finiteDimensional_of_finrank_three hV
  have h := ncard_hyperplanes_containing (⊥ : Projectivization.Subspace K V)
    (by omega : 1 ≤ Module.finrank K V)
  rw [Projectivization.Subspace.submodule.map_bot, finrank_bot, Nat.sub_zero, hV] at h
  have hset : {H : Projectivization.Subspace K V | (⊥ : Projectivization.Subspace K V) ≤ H ∧
      Module.finrank K H.submodule = 3 - 1} = planeLines K V := by
    ext L; simp [planeLines_def]
  rw [hset] at h
  rw [h, qSum_succ, qSum_succ, qSum_one, pow_one]
  ring

/-- Every projective line in `ℙ K V` contains `q + 1` points. -/
theorem ncard_line_eq_add_one {L : Projectivization.Subspace K V} (hL : L ∈ planeLines K V) :
    (L : Set (ℙ K V)).ncard = Nat.card K + 1 := by
  have : FiniteDimensional K V := finiteDimensional_of_finrank_three hV
  rw [ncard_subspace_eq_qSum, mem_planeLines_iff.mp hL, qSum_succ, qSum_one, pow_one, add_comm]

/-- Every projective line `L` in a projective plane misses at least one point. -/
theorem exists_point_notMem_line {L : Projectivization.Subspace K V} (hL : L ∈ planeLines K V) :
    ∃ p : ℙ K V, p ∉ L := by
  have : FiniteDimensional K V := finiteDimensional_of_finrank_three hV
  have : Finite (ℙ K V) := finite_projectivization_of_finite
  by_contra! h
  have huniv : (L : Set (ℙ K V)) = Set.univ := Set.eq_univ_iff_forall.mpr h
  have hcard := congrArg Set.ncard huniv
  rw [ncard_line_eq_add_one hV hL, ncard_univ_plane_eq hV] at hcard
  have hq : 1 < Nat.card K := Finite.one_lt_card
  nlinarith

/-- Every point `p` in a projective plane misses at least one projective line. -/
theorem exists_line_notMem_point (p : ℙ K V) :
    ∃ L ∈ planeLines K V, p ∉ L := by
  have : FiniteDimensional K V := finiteDimensional_of_finrank_three hV
  have : Finite (Projectivization.Subspace K V) := finite_subspace_of_finite
  by_contra! h
  have hsub : planeLines K V ⊆ linePencil p := fun L hL ↦ ⟨h L hL, hL⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [ncard_planeLines_eq hV, ncard_linePencil, hV, show (3 - 1 : ℕ) = 2 by rfl,
    qSum_succ, qSum_one, pow_one] at hle
  have hq : 1 < Nat.card K := Finite.one_lt_card
  nlinarith

/-- Sum of `|L ∩ B|` over all lines `L` of `ℙ K V` equals `(q + 1) * |B|`. -/
theorem sum_ncard_line_inter_eq (B : Set (ℙ K V)) :
    ∑ L ∈ (planeLines_finite hV).toFinset, ((L : Set (ℙ K V)) ∩ B).ncard =
      (Nat.card K + 1) * B.ncard := by
  classical
  have : FiniteDimensional K V := finiteDimensional_of_finrank_three hV
  have : Finite (ℙ K V) := finite_projectivization_of_finite
  have : Finite (Projectivization.Subspace K V) := finite_subspace_of_finite
  have hdc := PaperLib.Set.sum_ncard_rel_eq_sum_ncard_rel (planeLines_finite hV)
    (Set.toFinite B) (fun (L : Projectivization.Subspace K V) (p : ℙ K V) ↦ p ∈ L)
  have hlhs : ∑ L ∈ (planeLines_finite hV).toFinset,
      {p ∈ B | p ∈ L}.ncard =
      ∑ L ∈ (planeLines_finite hV).toFinset, ((L : Set (ℙ K V)) ∩ B).ncard := by
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    congr 1; ext p; simp [Set.mem_inter_iff, SetLike.mem_coe, and_comm]
  have hrhs : ∑ p ∈ (Set.toFinite B).toFinset,
      {L ∈ planeLines K V | p ∈ L}.ncard = (Nat.card K + 1) * B.ncard := by
    have hterm : ∀ p ∈ (Set.toFinite B).toFinset,
        {L ∈ planeLines K V | p ∈ L}.ncard = Nat.card K + 1 := fun p _ ↦ by
      have heq : {L ∈ planeLines K V | p ∈ L} = linePencil p := by
        ext L; simp [planeLines_def, linePencil_def, and_comm]
      rw [heq, ncard_linePencil, hV, show (3 - 1 : ℕ) = 2 by rfl, qSum_succ, qSum_one, pow_one]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card B (Set.toFinite B), mul_comm]
  exact hlhs.symm.trans (hdc.trans hrhs)

/-- Sum of `|L ∩ B| * (|L ∩ B| - 1)` over all lines `L` of `ℙ K V` equals `|B| * (|B| - 1)`. -/
theorem sum_ncard_line_inter_mul_sub_one_eq (B : Set (ℙ K V)) :
    ∑ L ∈ (planeLines_finite hV).toFinset,
        ((L : Set (ℙ K V)) ∩ B).ncard * (((L : Set (ℙ K V)) ∩ B).ncard - 1) =
      B.ncard * (B.ncard - 1) := by
  classical
  have : FiniteDimensional K V := finiteDimensional_of_finrank_three hV
  have : Finite (ℙ K V) := finite_projectivization_of_finite
  have : Finite (Projectivization.Subspace K V) := finite_subspace_of_finite
  let Bf : Finset (ℙ K V) := (Set.toFinite B).toFinset
  let Lf : Finset (Projectivization.Subspace K V) := (planeLines_finite hV).toFinset
  let P := {q : ℙ K V × ℙ K V // q.1 ∈ Bf ∧ q.2 ∈ Bf ∧ q.1 ≠ q.2}
  have : Fintype P := Fintype.ofFinite P
  have (L : Projectivization.Subspace K V) : Fintype {q : P // q.1.1 ∈ L ∧ q.1.2 ∈ L} :=
    Fintype.ofFinite _
  have hP_card : Fintype.card P = B.ncard * (B.ncard - 1) := by
    have heq : P ≃ Σ x : Bf, {y : Bf // y ≠ x} :=
      { toFun := fun q ↦
          ⟨⟨q.1.1, q.2.1⟩, ⟨⟨q.1.2, q.2.2.1⟩, fun h ↦ q.2.2.2 (congrArg Subtype.val h).symm⟩⟩
        invFun := fun xy ↦ ⟨(xy.1.1, xy.2.1.1), xy.1.2, xy.2.1.2,
          fun h ↦ xy.2.2 (Subtype.ext h.symm)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
    have hfib : ∀ x : Bf, Fintype.card {y : Bf // y ≠ x} = B.ncard - 1 := fun x ↦ by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe,
        ← Set.ncard_eq_toFinset_card B (Set.toFinite B)]
    simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    rw [← Set.ncard_eq_toFinset_card B (Set.toFinite B)]
  have hfib_L (L : Projectivization.Subspace K V) :
      Fintype.card {q : P // q.1.1 ∈ L ∧ q.1.2 ∈ L} =
        ((L : Set (ℙ K V)) ∩ B).ncard * (((L : Set (ℙ K V)) ∩ B).ncard - 1) := by
    let IB : Finset (ℙ K V) := (Set.toFinite ((L : Set (ℙ K V)) ∩ B)).toFinset
    have hIB_card : IB.card = ((L : Set (ℙ K V)) ∩ B).ncard :=
      (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
    have heq : {q : P // q.1.1 ∈ L ∧ q.1.2 ∈ L} ≃ Σ x : IB, {y : IB // y ≠ x} :=
      { toFun := fun q ↦
          ⟨⟨q.1.1.1,
              (Set.Finite.mem_toFinset _).mpr ⟨q.2.1, (Set.Finite.mem_toFinset _).mp q.1.2.1⟩⟩,
           ⟨⟨q.1.1.2,
              (Set.Finite.mem_toFinset _).mpr ⟨q.2.2, (Set.Finite.mem_toFinset _).mp q.1.2.2.1⟩⟩,
            fun h ↦ q.1.2.2.2 (congrArg Subtype.val h).symm⟩⟩
        invFun := fun xy ↦
          ⟨⟨(xy.1.1, xy.2.1.1),
            (Set.Finite.mem_toFinset _).mpr ((Set.Finite.mem_toFinset _).mp xy.1.2).2,
            (Set.Finite.mem_toFinset _).mpr ((Set.Finite.mem_toFinset _).mp xy.2.1.2).2,
            fun h ↦ xy.2.2 (Subtype.ext h.symm)⟩,
           ((Set.Finite.mem_toFinset _).mp xy.1.2).1,
           ((Set.Finite.mem_toFinset _).mp xy.2.1.2).1⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
    have hfib : ∀ x : IB, Fintype.card {y : IB // y ≠ x} = IB.card - 1 := fun x ↦ by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe]
    simp [hfib, hIB_card]
  have hmap : ∀ q : P, joinLine q.1.1 q.1.2 ∈ Lf := fun q ↦
    (Set.Finite.mem_toFinset _).mpr <|
      finrank_submodule_joinLine_eq_two_iff.mpr q.2.2.2
  have huniq : ∀ q : P, ∀ L ∈ Lf, q.1.1 ∈ L ∧ q.1.2 ∈ L ↔ L = joinLine q.1.1 q.1.2 :=
    fun q L hL ↦ ⟨fun hqL ↦
      eq_joinLine_of_mem_linePencil
        ⟨hqL.1, mem_planeLines_iff.mp ((Set.Finite.mem_toFinset _).mp hL)⟩
        hqL.2 q.2.2.2.symm,
      fun heq ↦ heq ▸ ⟨mem_joinLine_left _ _, mem_joinLine_right _ _⟩⟩
  have hsplit : Fintype.card P =
      ∑ L ∈ Lf, Fintype.card {q : P // q.1.1 ∈ L ∧ q.1.2 ∈ L} := by
    have heq_sig : P ≃ Σ L : Lf, {q : P // q.1.1 ∈ L.1 ∧ q.1.2 ∈ L.1} :=
      { toFun := fun q ↦ ⟨⟨joinLine q.1.1 q.1.2, hmap q⟩, q, mem_joinLine_left _ _,
          mem_joinLine_right _ _⟩
        invFun := fun lq ↦ lq.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨L, q, hq1, hq2⟩ ↦ by
          have hL : L.1 = joinLine q.1.1 q.1.2 :=
            ((huniq q L.1 L.2).mp ⟨hq1, hq2⟩)
          exact Sigma.subtype_ext (Subtype.ext hL.symm) rfl }
    rw [Fintype.card_congr heq_sig, Fintype.card_sigma, ← Finset.sum_coe_sort Lf]
  rw [← hP_card, hsplit]
  exact Finset.sum_congr rfl fun L _ ↦ (hfib_L L).symm

end PlaneIncidence

/-! ### 4. Bruen's Theorem (1971) -/

section BruenTheorem

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]

/-- Every projective line `L` meets a nontrivial blocking set `B` in at most `|B| - q` points. -/
theorem ncard_inter_le_sub_of_isNontrivialBlockingSet (hV : Module.finrank K V = 3)
    {B : Set (ℙ K V)} (hB : IsNontrivialBlockingSet B) {L : Projectivization.Subspace K V}
    (hL : L ∈ planeLines K V) :
    ((L : Set (ℙ K V)) ∩ B).ncard ≤ B.ncard - Nat.card K := by
  classical
  have : FiniteDimensional K V := finiteDimensional_of_finrank_three hV
  have : Finite (ℙ K V) := finite_projectivization_of_finite
  have : Finite (Projectivization.Subspace K V) := finite_subspace_of_finite
  obtain ⟨Q, hQL, hQB⟩ : ∃ Q : ℙ K V, Q ∈ L ∧ Q ∉ B := by
    by_contra! hall
    exact hB.not_subset_line (mem_planeLines_iff.mp hL) hall
  let Pset : Set (Projectivization.Subspace K V) := linePencil Q \ {L}
  have hLp : L ∈ linePencil Q := ⟨hQL, mem_planeLines_iff.mp hL⟩
  have heq : (Set.toFinite Pset).toFinset = (Set.toFinite (linePencil Q)).toFinset.erase L := by
    ext M; simp [Pset, and_comm]
  have hP_card : (Set.toFinite Pset).toFinset.card = Nat.card K := by
    have hcard_pencil : (Set.toFinite (linePencil Q)).toFinset.card = Nat.card K + 1 := by
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ncard_linePencil, hV,
        show (3 - 1 : ℕ) = 2 by rfl, qSum_succ, qSum_one, pow_one]; omega
    rw [heq, Finset.card_erase_of_mem ((Set.Finite.mem_toFinset _).mpr hLp), hcard_pencil]
    omega
  let f : Projectivization.Subspace K V → Finset (ℙ K V) :=
    fun M ↦ (Set.toFinite (((M : Set (ℙ K V)) ∩ B) \ {Q})).toFinset
  have hdisj :
      ((Set.toFinite (linePencil Q)).toFinset :
        Set (Projectivization.Subspace K V)).PairwiseDisjoint f := by
    intro M₁ hM₁ M₂ hM₂ hne
    change Disjoint (f M₁) (f M₂)
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    have h1 := (Set.Finite.mem_toFinset _).mp hx₁
    have h2 := (Set.Finite.mem_toFinset _).mp hx₂
    exact Set.disjoint_left.mp (linePencil_pairwiseDisjoint Q
      ((Set.Finite.mem_toFinset _).mp hM₁) ((Set.Finite.mem_toFinset _).mp hM₂) hne)
      ⟨h1.1.1, h1.2⟩ ⟨h2.1.1, h2.2⟩
  have hsub : ((Set.toFinite (linePencil Q)).toFinset).biUnion f ⊆
      (Set.toFinite B).toFinset := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨M, _, hxM⟩
    exact (Set.Finite.mem_toFinset _).mpr ((Set.Finite.mem_toFinset _).mp hxM).1.2
  have hsum_le : ∑ M ∈ (Set.toFinite (linePencil Q)).toFinset, (f M).card ≤ B.ncard := by
    rw [← Finset.card_biUnion hdisj, Set.ncard_eq_toFinset_card B (Set.toFinite B)]
    exact Finset.card_le_card hsub
  have hL_card : (f L).card = ((L : Set (ℙ K V)) ∩ B).ncard := by
    have hdiff : (((L : Set (ℙ K V)) ∩ B) \ {Q}) = (L : Set (ℙ K V)) ∩ B := by
      ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hxQ ↦ hQB (hxQ ▸ h.2)⟩⟩
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    change (((L : Set (ℙ K V)) ∩ B) \ {Q}).ncard = _
    rw [hdiff]
  have hother_ge : ∀ M ∈ (Set.toFinite Pset).toFinset, 1 ≤ (f M).card := fun M hM ↦ by
    have hMp : M ∈ linePencil Q := ((Set.Finite.mem_toFinset _).mp hM).1
    obtain ⟨x, hxM, hxB⟩ := hB.isBlockingSet M hMp.2
    refine Finset.card_pos.mpr ⟨x, (Set.Finite.mem_toFinset _).mpr ⟨⟨hxM, hxB⟩, ?_⟩⟩
    rintro rfl; exact hQB hxB
  have hsplit : ∑ M ∈ (Set.toFinite (linePencil Q)).toFinset, (f M).card =
      (f L).card + ∑ M ∈ (Set.toFinite Pset).toFinset, (f M).card := by
    rw [heq, ← Finset.add_sum_erase _ (fun M ↦ (f M).card) ((Set.Finite.mem_toFinset _).mpr hLp)]
  have hP_sum : Nat.card K ≤ ∑ M ∈ (Set.toFinite Pset).toFinset, (f M).card := by
    calc Nat.card K = ∑ _ ∈ (Set.toFinite Pset).toFinset, 1 := by simp [hP_card]
      _ ≤ ∑ M ∈ (Set.toFinite Pset).toFinset, (f M).card := Finset.sum_le_sum hother_ge
  omega

/-- Every nontrivial blocking set in `ℙ K V` (`dim_K V = 3`) has cardinality at least `q + 1`. -/
theorem natCard_add_one_le_ncard_of_isNontrivialBlockingSet (hV : Module.finrank K V = 3)
    {B : Set (ℙ K V)} (hB : IsNontrivialBlockingSet B) :
    Nat.card K + 1 ≤ B.ncard := by
  have : FiniteDimensional K V := finiteDimensional_of_finrank_three hV
  have : Finite (ℙ K V) := finite_projectivization_of_finite
  obtain ⟨L, hL⟩ : ∃ L : Projectivization.Subspace K V, L ∈ planeLines K V := by
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank K V)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨L, hL, _⟩ := exists_line_notMem_point hV (mk K v hv)
    exact ⟨L, hL⟩
  obtain ⟨x, hxL, hxB⟩ := hB.isBlockingSet L (mem_planeLines_iff.mp hL)
  have hpos : 1 ≤ ((L : Set (ℙ K V)) ∩ B).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hxL, hxB⟩
  have hle := ncard_inter_le_sub_of_isNontrivialBlockingSet hV hB hL
  omega

/-- **Bruen's Theorem (1971, integer squared form)**: for any nontrivial blocking set `B` in
`ℙ K V` (`dim_K V = 3`), `q ≤ (|B| - q - 1)^2`. -/
theorem natCard_le_sq_of_isNontrivialBlockingSet (hV : Module.finrank K V = 3)
    {B : Set (ℙ K V)} (hB : IsNontrivialBlockingSet B) :
    Nat.card K ≤ (B.ncard - Nat.card K - 1) ^ 2 := by
  classical
  have : FiniteDimensional K V := finiteDimensional_of_finrank_three hV
  have : Finite (ℙ K V) := finite_projectivization_of_finite
  have : Finite (Projectivization.Subspace K V) := finite_subspace_of_finite
  set q : ℕ := Nat.card K
  have hq : 1 < q := Finite.one_lt_card
  have hBk1 : q + 1 ≤ B.ncard := natCard_add_one_le_ncard_of_isNontrivialBlockingSet hV hB
  set k : ℕ := B.ncard - q
  have hk1 : 1 ≤ k := by omega
  have hBk : B.ncard = q + k := by omega
  let Lf := (planeLines_finite hV).toFinset
  have h_one_le : ∀ L ∈ Lf, 1 ≤ ((L : Set (ℙ K V)) ∩ B).ncard := fun L hL ↦
    (Set.ncard_pos (Set.toFinite _)).mpr
      (hB.isBlockingSet L (mem_planeLines_iff.mp ((Set.Finite.mem_toFinset _).mp hL)))
  have hlhs_z : (B.ncard : ℤ) * ((B.ncard : ℤ) - 1) =
      ∑ L ∈ Lf, (((L : Set (ℙ K V)) ∩ B).ncard : ℤ) *
        ((((L : Set (ℙ K V)) ∩ B).ncard : ℤ) - 1) := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ B.ncard), ← Nat.cast_mul,
      ← sum_ncard_line_inter_mul_sub_one_eq hV B, Nat.cast_sum]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    have h1 := h_one_le L hL
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
  have hrhs_z : ∑ L ∈ Lf, (k : ℤ) * ((((L : Set (ℙ K V)) ∩ B).ncard : ℤ) - 1) =
      (k : ℤ) * (((q + 1 : ℤ) * B.ncard) - (q ^ 2 + q + 1)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Nat.cast_sum, sum_ncard_line_inter_eq hV B,
      Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _),
      ncard_planeLines_eq hV]
    push_cast [q]; ring
  have hineq_z : (B.ncard : ℤ) * (B.ncard - 1) ≤
      (k : ℤ) * ((q + 1) * B.ncard - (q ^ 2 + q + 1)) := by
    have hsum_z : ∑ L ∈ Lf, (((L : Set (ℙ K V)) ∩ B).ncard : ℤ) *
          ((((L : Set (ℙ K V)) ∩ B).ncard : ℤ) - 1) ≤
        ∑ L ∈ Lf, (k : ℤ) * ((((L : Set (ℙ K V)) ∩ B).ncard : ℤ) - 1) := by
      refine Finset.sum_le_sum fun L hL ↦ ?_
      have h1 := h_one_le L hL
      have h2 := ncard_inter_le_sub_of_isNontrivialBlockingSet hV hB
        ((Set.Finite.mem_toFinset _).mp hL)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2) (by omega)
    rw [← hlhs_z, hrhs_z] at hsum_z
    exact hsum_z
  have hBk_z : (B.ncard : ℤ) = (q : ℤ) + k := by exact_mod_cast hBk
  rw [hBk_z] at hineq_z
  have hq_mul : (q : ℤ) * q ≤ (q : ℤ) * ((k : ℤ) - 1) ^ 2 := by nlinarith
  have hq_pos : (0 : ℤ) < q := by omega
  have hsq_z : (q : ℤ) ≤ ((k : ℤ) - 1) ^ 2 := le_of_mul_le_mul_left hq_mul hq_pos
  have hk_sub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hgoal_z : (q : ℤ) ≤ ((B.ncard - q - 1 : ℕ) : ℤ) ^ 2 := by
    simpa [k, hk_sub] using hsq_z
  exact_mod_cast hgoal_z

/-- **Bruen's Theorem (1971)**: every nontrivial blocking set `B` in a finite projective plane
`ℙ K V` (`dim_K V = 3`) satisfies `|B| ≥ q + √q + 1`. -/
theorem bruen_ncard_ge (hV : Module.finrank K V = 3) {B : Set (ℙ K V)}
    (hB : IsNontrivialBlockingSet B) :
    (Nat.card K : ℝ) + Real.sqrt (Nat.card K) + 1 ≤ (B.ncard : ℝ) := by
  have hBk1 := natCard_add_one_le_ncard_of_isNontrivialBlockingSet hV hB
  have hsq := natCard_le_sq_of_isNontrivialBlockingSet hV hB
  have hsq_r : (Nat.card K : ℝ) ≤ ((B.ncard - Nat.card K - 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hsq
  have hsqrt : Real.sqrt (Nat.card K) ≤ ((B.ncard - Nat.card K - 1 : ℕ) : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hsq_r⟩
  have hsub_r : ((B.ncard - Nat.card K - 1 : ℕ) : ℝ) = (B.ncard : ℝ) - Nat.card K - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  linarith

end BruenTheorem

/-! ### 5. Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma ne_zero_100 : (![1, 0, 0] : Fin 3 → ZMod 3) ≠ 0 := by
  intro h; simpa using congrFun h 0

private lemma ne_zero_010 : (![0, 1, 0] : Fin 3 → ZMod 3) ≠ 0 := by
  intro h; simpa using congrFun h 1

private lemma ne_zero_001 : (![0, 0, 1] : Fin 3 → ZMod 3) ≠ 0 := by
  intro h; simpa using congrFun h 2

private lemma ne_zero_120 : (![1, 2, 0] : Fin 3 → ZMod 3) ≠ 0 := by
  intro h; simpa using congrFun h 0

private lemma ne_zero_012 : (![0, 1, 2] : Fin 3 → ZMod 3) ≠ 0 := by
  intro h; simpa using congrFun h 1

private lemma ne_zero_201 : (![2, 0, 1] : Fin 3 → ZMod 3) ≠ 0 := by
  intro h; simpa using congrFun h 2

private def zmod3TriangleList : List (ℙ (ZMod 3) (Fin 3 → ZMod 3)) :=
  [mk (ZMod 3) ![1, 0, 0] ne_zero_100,
   mk (ZMod 3) ![0, 1, 0] ne_zero_010,
   mk (ZMod 3) ![0, 0, 1] ne_zero_001,
   mk (ZMod 3) ![1, 2, 0] ne_zero_120,
   mk (ZMod 3) ![0, 1, 2] ne_zero_012,
   mk (ZMod 3) ![2, 0, 1] ne_zero_201]

private def zmod3Triangle : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3)) :=
  {p | p ∈ zmod3TriangleList}

private lemma mk_ne_zmod3 {u v : Fin 3 → ZMod 3} (hu : u ≠ 0) (hv : v ≠ 0)
    (i j : Fin 3) (hd : u i * v j ≠ u j * v i) :
    mk (ZMod 3) u hu ≠ mk (ZMod 3) v hv := by
  intro heq
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' (ZMod 3) u v hu hv).mp heq
  have hi := congrFun hc i; have hj := congrFun hc j
  simp only [Pi.smul_apply, smul_eq_mul] at hi hj
  exact hd (by rw [← hi, ← hj]; ring)

private lemma linearForm_eq_zmod3 {ℓ : MvPolynomial (Fin 3) (ZMod 3)}
    (hℓ : ℓ.IsHomogeneous 1) :
    ℓ = C (ℓ.coeff (Finsupp.single 0 1)) * X 0 +
      C (ℓ.coeff (Finsupp.single 1 1)) * X 1 +
      C (ℓ.coeff (Finsupp.single 2 1)) * X 2 := by
  ext m
  by_cases hm : m.degree = 1
  · have hsum : m 0 + m 1 + m 2 = 1 := by
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_three, add_assoc] using hm
    have hcases : (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 0) ∨
        (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · have hm0 : m = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0, h1, h2]
      rw [hm0]; simp
    · have hm1 : m = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1, h2]
      rw [hm1]; simp
    · have hm2 : m = Finsupp.single 2 1 := by ext i; fin_cases i <;> simp [h0, h1, h2]
      rw [hm2]; simp
  · rw [hℓ.coeff_eq_zero hm]
    have hne0 : Finsupp.single 0 1 ≠ m := fun h ↦ hm (by simp [← h])
    have hne1 : Finsupp.single 1 1 ≠ m := fun h ↦ hm (by simp [← h])
    have hne2 : Finsupp.single 2 1 ≠ m := fun h ↦ hm (by simp [← h])
    simp [coeff_C_mul, coeff_X, hne0, hne1, hne2]

private lemma eval_linearForm_zmod3 {ℓ : MvPolynomial (Fin 3) (ZMod 3)}
    (hℓ : ℓ.IsHomogeneous 1) :
    ∀ v : Fin 3 → ZMod 3, eval v ℓ =
      ℓ.coeff (Finsupp.single 0 1) * v 0 + ℓ.coeff (Finsupp.single 1 1) * v 1 +
        ℓ.coeff (Finsupp.single 2 1) * v 2 := by
  intro v
  conv_lhs => rw [linearForm_eq_zmod3 hℓ]
  simp [add_assoc]

private lemma zmod3_nonzero_add_eq_zero :
    ∀ a b c : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      a + 2 * b = 0 ∨ b + 2 * c = 0 ∨ 2 * a + c = 0 := by
  decide

private lemma zmod3_filter_zero_length_le_three :
    ∀ a b c : ZMod 3, ¬ (a = 0 ∧ b = 0 ∧ c = 0) →
      (([a, b, c, a + 2 * b, b + 2 * c, 2 * a + c] : List (ZMod 3)).filter (· = 0)).length ≤
        3 := by
  decide

private lemma filter_cons_length_eq {α β : Type*} (P : α → Bool) (Q : β → Bool)
    {a : α} {b : β} {as : List α} {bs : List β}
    (hab : P a = true ↔ Q b = true)
    (htail : (as.filter P).length = (bs.filter Q).length) :
    ((a :: as).filter P).length = ((b :: bs).filter Q).length := by
  by_cases h : P a = true
  · have h' : Q b = true := hab.mp h
    simp [h, h', htail]
  · have h' : Q b ≠ true := mt hab.mpr h
    have hf : P a = false := Bool.eq_false_iff.mpr h
    have hf' : Q b = false := Bool.eq_false_iff.mpr h'
    simp [hf, hf', htail]

/-- Positive witness in `ℙ (ZMod 3) (Fin 3 → ZMod 3)`: the six-point projective triangle is a
nontrivial blocking set of cardinality `6 ≥ 3 + √3 + 1`. -/
theorem exists_isNontrivialBlockingSet_zmod_three :
    ∃ B : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3)),
      IsNontrivialBlockingSet B ∧ B.ncard = 6 := by
  classical
  let p0 := mk (ZMod 3) ![1, 0, 0] ne_zero_100
  let p1 := mk (ZMod 3) ![0, 1, 0] ne_zero_010
  let p2 := mk (ZMod 3) ![0, 0, 1] ne_zero_001
  let p3 := mk (ZMod 3) ![1, 2, 0] ne_zero_120
  let p4 := mk (ZMod 3) ![0, 1, 2] ne_zero_012
  let p5 := mk (ZMod 3) ![2, 0, 1] ne_zero_201
  have h01 : p0 ≠ p1 := mk_ne_zmod3 _ _ 0 1 (by decide)
  have h02 : p0 ≠ p2 := mk_ne_zmod3 _ _ 0 2 (by decide)
  have h03 : p0 ≠ p3 := mk_ne_zmod3 _ _ 0 1 (by decide)
  have h04 : p0 ≠ p4 := mk_ne_zmod3 _ _ 0 1 (by decide)
  have h05 : p0 ≠ p5 := mk_ne_zmod3 _ _ 0 2 (by decide)
  have h12 : p1 ≠ p2 := mk_ne_zmod3 _ _ 1 2 (by decide)
  have h13 : p1 ≠ p3 := mk_ne_zmod3 _ _ 0 1 (by decide)
  have h14 : p1 ≠ p4 := mk_ne_zmod3 _ _ 1 2 (by decide)
  have h15 : p1 ≠ p5 := mk_ne_zmod3 _ _ 0 1 (by decide)
  have h23 : p2 ≠ p3 := mk_ne_zmod3 _ _ 0 2 (by decide)
  have h24 : p2 ≠ p4 := mk_ne_zmod3 _ _ 1 2 (by decide)
  have h25 : p2 ≠ p5 := mk_ne_zmod3 _ _ 0 2 (by decide)
  have h34 : p3 ≠ p4 := mk_ne_zmod3 _ _ 0 1 (by decide)
  have h35 : p3 ≠ p5 := mk_ne_zmod3 _ _ 1 2 (by decide)
  have h45 : p4 ≠ p5 := mk_ne_zmod3 _ _ 0 1 (by decide)
  have hnd : zmod3TriangleList.Nodup := by
    simp only [zmod3TriangleList, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false,
      not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩,
      ⟨h34, h35⟩, h45⟩
  have hcardB : zmod3Triangle.ncard = 6 := by
    have heq : zmod3Triangle = (zmod3TriangleList.toFinset : Set _) := by
      ext p; simp [zmod3Triangle]
    rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
    rfl
  refine ⟨zmod3Triangle, ?_, hcardB⟩
  rw [isNontrivialBlockingSet_iff]
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨ℓ, hℓ, _, hL_eq⟩ := exists_linearForm_projectiveZeroSet_eq L hL
    let a := ℓ.coeff (Finsupp.single 0 1)
    let b := ℓ.coeff (Finsupp.single 1 1)
    let c := ℓ.coeff (Finsupp.single 2 1)
    have hmem (v : Fin 3 → ZMod 3) (hv : v ≠ 0) (hvB : mk (ZMod 3) v hv ∈ zmod3Triangle)
        (h0 : a * v 0 + b * v 1 + c * v 2 = 0) :
        ((L : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3))) ∩ zmod3Triangle).Nonempty := by
      refine ⟨mk (ZMod 3) v hv, ?_, hvB⟩
      rw [← hL_eq, hℓ.mem_projectiveZeroSet_mk_iff hv, aeval_eq_eval, eval_linearForm_zmod3 hℓ]
      exact h0
    by_cases ha : a = 0
    · exact hmem ![1, 0, 0] ne_zero_100 (by simp [zmod3Triangle, zmod3TriangleList]) (by simp [ha])
    · by_cases hb : b = 0
      · exact hmem ![0, 1, 0] ne_zero_010
          (by simp [zmod3Triangle, zmod3TriangleList]) (by simp [hb])
      · by_cases hc : c = 0
        · exact hmem ![0, 0, 1] ne_zero_001
            (by simp [zmod3Triangle, zmod3TriangleList]) (by simp [hc])
        · have hcases := zmod3_nonzero_add_eq_zero a b c ha hb hc
          rcases hcases with hab | hbc | hac
          · exact hmem ![1, 2, 0] ne_zero_120 (by simp [zmod3Triangle, zmod3TriangleList])
              (by simpa [mul_comm b 2] using hab)
          · exact hmem ![0, 1, 2] ne_zero_012 (by simp [zmod3Triangle, zmod3TriangleList])
              (by simpa [mul_comm c 2] using hbc)
          · exact hmem ![2, 0, 1] ne_zero_201 (by simp [zmod3Triangle, zmod3TriangleList])
              (by simpa [mul_comm a 2] using hac)
  · intro L hL hsub
    obtain ⟨ℓ, hℓ, hℓ0, hL_eq⟩ := exists_linearForm_projectiveZeroSet_eq L hL
    let a := ℓ.coeff (Finsupp.single 0 1)
    let b := ℓ.coeff (Finsupp.single 1 1)
    let c := ℓ.coeff (Finsupp.single 2 1)
    have habc : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by
      rintro ⟨ha, hb, hc⟩
      apply hℓ0
      rw [linearForm_eq_zmod3 hℓ]
      simp [a, b, c, ha, hb, hc]
    have h_on_line (v : Fin 3 → ZMod 3) (hv : v ≠ 0) :
        mk (ZMod 3) v hv ∈ (L : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3))) ↔
          a * v 0 + b * v 1 + c * v 2 = 0 := by
      rw [← hL_eq, hℓ.mem_projectiveZeroSet_mk_iff hv, aeval_eq_eval, eval_linearForm_zmod3 hℓ]
    let vals : List (ZMod 3) := [a, b, c, a + 2 * b, b + 2 * c, 2 * a + c]
    have hcount_le : (vals.filter (· = 0)).length ≤ 3 :=
      zmod3_filter_zero_length_le_three a b c habc
    let S : Finset (ℙ (ZMod 3) (Fin 3 → ZMod 3)) :=
      (Set.toFinite ((L : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3))) ∩ zmod3Triangle)).toFinset
    have hS_card : S.card = 4 := by
      have heq : (L : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3))) ∩ zmod3Triangle =
          (L : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3))) := Set.inter_eq_left.mpr hsub
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), heq,
        ncard_line_eq_add_one (by simp) (mem_planeLines_iff.mpr hL), Nat.card_zmod]
    have hS_le : S.card ≤ (vals.filter (· = 0)).length := by
      have hS_filt : S = (zmod3TriangleList.toFinset).filter (fun p ↦ p ∈ L) := by
        ext p; simp [S, zmod3Triangle, and_comm]
      rw [hS_filt]
      have hlist : ((zmod3TriangleList.toFinset).filter (fun p ↦ p ∈ L)).card ≤
          (zmod3TriangleList.filter (fun p ↦ p ∈ L)).length := by
        calc ((zmod3TriangleList.toFinset).filter (fun p ↦ p ∈ L)).card
            = ((zmod3TriangleList.filter (fun p ↦ p ∈ L)).toFinset).card := by
              congr 1; ext p; simp
          _ ≤ (zmod3TriangleList.filter (fun p ↦ p ∈ L)).length := List.toFinset_card_le _
      refine hlist.trans (le_of_eq ?_)
      have hm0 : (p0 ∈ L) ↔ (a = 0) := by
        simpa [p0] using h_on_line ![1, 0, 0] ne_zero_100
      have hm1 : (p1 ∈ L) ↔ (b = 0) := by
        simpa [p1] using h_on_line ![0, 1, 0] ne_zero_010
      have hm2 : (p2 ∈ L) ↔ (c = 0) := by
        simpa [p2] using h_on_line ![0, 0, 1] ne_zero_001
      have hm3 : (p3 ∈ L) ↔ (a + 2 * b = 0) := by
        simpa [p3, mul_comm b 2] using h_on_line ![1, 2, 0] ne_zero_120
      have hm4 : (p4 ∈ L) ↔ (b + 2 * c = 0) := by
        simpa [p4, mul_comm c 2] using h_on_line ![0, 1, 2] ne_zero_012
      have hm5 : (p5 ∈ L) ↔ (2 * a + c = 0) := by
        simpa [p5, mul_comm a 2] using h_on_line ![2, 0, 1] ne_zero_201
      refine filter_cons_length_eq _ _ (by simpa using hm0) ?_
      refine filter_cons_length_eq _ _ (by simpa using hm1) ?_
      refine filter_cons_length_eq _ _ (by simpa using hm2) ?_
      refine filter_cons_length_eq _ _ (by simpa using hm3) ?_
      refine filter_cons_length_eq _ _ (by simpa using hm4) ?_
      exact filter_cons_length_eq _ _ (by simpa using hm5) rfl
    omega

/-- Negative witness in `ℙ (ZMod 2) (Fin 3 → ZMod 2)`: the Fano plane admits no nontrivial
blocking set. -/
theorem not_isNontrivialBlockingSet_zmod_two (B : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) :
    ¬ IsNontrivialBlockingSet B := by
  intro hB
  have hdim : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := by simp
  have hBc_blk : IsBlockingSet 2 Bᶜ := fun L hL ↦ by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : (L : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) ⊆ B := fun p hp ↦ by
      by_contra hpB
      have hp_mem : p ∈ (L : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) ∩ Bᶜ := ⟨hp, hpB⟩
      rw [hemp] at hp_mem
      exact hp_mem
    exact hB.not_subset_line hL hsub
  have hBc_le := bose_burton_card_le (K := ZMod 2) (V := Fin 3 → ZMod 2) (k := 2)
    (by omega) (by rw [hdim]; omega) hBc_blk
  rw [hdim, show 3 - 2 + 1 = 2 by rfl, qSum_succ, qSum_one, pow_one, Nat.card_zmod] at hBc_le
  have hsum : B.ncard + Bᶜ.ncard = 7 := by
    rw [Set.ncard_add_ncard_compl B, ← Set.ncard_univ, ncard_univ_plane_eq hdim, Nat.card_zmod]
    norm_num
  have : B.ncard ≤ 4 := by omega
  have hB_ge : 3 ≤ B.ncard := by
    have h1 := natCard_add_one_le_ncard_of_isNontrivialBlockingSet hdim hB
    rwa [Nat.card_zmod] at h1
  have hsq := natCard_le_sq_of_isNontrivialBlockingSet hdim hB
  rw [Nat.card_zmod] at hsq
  have hcases : B.ncard = 3 ∨ B.ncard = 4 := by omega
  rcases hcases with h3 | h4
  · simp [h3] at hsq
  · simp [h4] at hsq

end Witnesses

end PaperLib.Projectivization
