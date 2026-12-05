module

public import PaperLib.Probability.FreeProbability.Infinitesimal.Cumulant
public import TauCeti.Probability.FreeProbability.Distribution.Limit

import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.Interval
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.FreeProbability.Distribution.Free

/-!
# Asymptotic Freeness and Asymptotic Infinitesimal Freeness

Asymptotic moment convergence, asymptotic freeness, and asymptotic infinitesimal freeness in
varying unital algebras over a commutative topological ring `R`:
1. Infinitesimal criteria (`isInfinitesimalFreeElements_jointDistribution_iff`,
   `isInfinitesimalFreeElements_iff_freeCumulant_eq_zero`) via Tseng's dual-number bridge.
2. `TendstoInInfinitesimalMoments`, functoriality, polynomial convergence/substitutions, limit
   normalization, `*`-moment compatibility, and `existsUnique_tendstoInInfinitesimalMoments`.
3. `IsAsymptoticallyFree`, `IsAsymptoticallyInfinitesimallyFree`, realization equivalences,
   functoriality, and subsingletons.
4. Noncrossing moment–cumulant criteria (`ncBlockCumulant`, `ncFreeMomentSum`,
   `ncInfFreeMomentSum`, `isAsymptoticallyFree_of_tendsto_sum_nc`,
   `isAsymptoticallyInfinitesimallyFree_of_tendsto_sum_nc`).
5. Positive `DualNumber ℚ` / `ℚ` witness and `Polynomial ℚ` / `ℚ` separation witness.

## Main declarations
* `PaperLib.ProbabilityTheory.isInfinitesimalFreeElements_jointDistribution_iff`,
  `PaperLib.ProbabilityTheory.isInfinitesimalFree_adjoin_of_freeCumulant_eq_zero`,
  `PaperLib.ProbabilityTheory.isInfinitesimalFreeElements_iff_freeCumulant_eq_zero`.
* `PaperLib.ProbabilityTheory.TendstoInInfinitesimalMoments`,
  `PaperLib.ProbabilityTheory.TendstoInInfinitesimalMoments.tendsto_infJointDistribution`,
  `PaperLib.ProbabilityTheory.TendstoInInfinitesimalMoments.subst`,
  `PaperLib.ProbabilityTheory.TendstoInInfinitesimalMoments.apply'_one_eq_zero`,
  `PaperLib.ProbabilityTheory.existsUnique_tendstoInInfinitesimalMoments`.
* `PaperLib.ProbabilityTheory.IsAsymptoticallyFree`,
  `PaperLib.ProbabilityTheory.isAsymptoticallyFree_iff_exists_algebra`,
  `PaperLib.ProbabilityTheory.IsAsymptoticallyInfinitesimallyFree`,
  `PaperLib.ProbabilityTheory.isAsymptoticallyInfinitesimallyFree_iff_exists_algebra`,
  `PaperLib.ProbabilityTheory.ncBlockCumulant`, `PaperLib.ProbabilityTheory.ncFreeMomentSum`,
  `PaperLib.ProbabilityTheory.ncInfFreeMomentSum`,
  `PaperLib.ProbabilityTheory.isAsymptoticallyFree_of_tendsto_sum_nc`,
  `PaperLib.ProbabilityTheory.isAsymptoticallyInfinitesimallyFree_of_tendsto_sum_nc`,
  `PaperLib.ProbabilityTheory.exists_isAsymptoticallyInfinitesimallyFree_dualNumber`,
  `exists_isAsymptoticallyFree_and_not_isAsymptoticallyInfinitesimallyFree` (in
  `PaperLib.ProbabilityTheory`).
-/

public section

open Filter Finset TauCeti
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### Infinitesimal generator and joint-distribution characterizations -/

section InfinitesimalDistribution
variable {R A B ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- Infinitesimal free independence of elements pulls back along any algebra homomorphism. -/
theorem isInfinitesimalFreeElements_map_iff (ψ ψ' : B →ₗ[R] R) (f : A →ₐ[R] B) (a : ι → A) :
    IsInfinitesimalFreeElements ψ ψ' (f ∘ a) ↔
      IsInfinitesimalFreeElements (ψ.comp f.toLinearMap) (ψ'.comp f.toLinearMap) a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f rfl rfl⟩
  rw [isInfinitesimalFreeElements_iff] at h ⊢
  refine IsInfinitesimalFree.mono (IsInfinitesimalFree.comap h f) fun i ↦ ?_
  rw [Function.comp_apply, ← AlgHom.map_adjoin_singleton]; exact Subalgebra.map_le.mp le_rfl

/-- Elements are infinitesimally free iff `FreeAlgebra.ι R` are infinitesimally free for their
joint distributions. -/
theorem isInfinitesimalFreeElements_jointDistribution_iff (φ φ' : A →ₗ[R] R) (a : ι → A) :
    IsInfinitesimalFreeElements (jointDistribution φ a) (jointDistribution φ' a)
        (FreeAlgebra.ι R) ↔ IsInfinitesimalFreeElements φ φ' a := by
  simpa only [jointDistribution_def, FreeAlgebra.ι_comp_lift] using
    (isInfinitesimalFreeElements_map_iff φ φ' (FreeAlgebra.lift R a) (FreeAlgebra.ι R)).symm

/-- Families with matching primary and infinitesimal joint distributions agree on infinitesimal
freeness. -/
theorem isInfinitesimalFreeElements_iff_of_jointDistribution_eq
    {φ φ' : A →ₗ[R] R} {ψ ψ' : B →ₗ[R] R} {a : ι → A} {b : ι → B}
    (h : jointDistribution φ a = jointDistribution ψ b)
    (h' : jointDistribution φ' a = jointDistribution ψ' b) :
    IsInfinitesimalFreeElements φ φ' a ↔ IsInfinitesimalFreeElements ψ ψ' b := by
  rw [← isInfinitesimalFreeElements_jointDistribution_iff φ φ' a,
    ← isInfinitesimalFreeElements_jointDistribution_iff ψ ψ' b, h, h']
end InfinitesimalDistribution

section InfinitesimalAdjoin
open scoped PaperLib.ProbabilityTheory.DualToeplitz
variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]

private theorem dualSubalgebra_adjoin_eq (G : Set A) : dualSubalgebra (Algebra.adjoin R G) =
    Algebra.adjoin (DualNumber R) (TrivSqZeroExt.inl '' G) := by
  refine le_antisymm ?_ (Algebra.adjoin_le fun _ ⟨_, hg, h⟩ ↦
    h ▸ inl_mem_dualSubalgebra.mpr (Algebra.subset_adjoin hg))
  have hinl : ∀ y ∈ Algebra.adjoin R G, (TrivSqZeroExt.inl y : DualNumber A) ∈
      Algebra.adjoin (DualNumber R) (TrivSqZeroExt.inl '' G) := fun y hy ↦ by
    induction hy using Algebra.adjoin_induction with
    | mem _ hg => exact Algebra.subset_adjoin (Set.mem_image_of_mem _ hg)
    | algebraMap r =>
      exact (show (TrivSqZeroExt.inl (algebraMap R A r) : DualNumber A) =
        algebraMap (DualNumber R) (DualNumber A) (TrivSqZeroExt.inl r) by ext <;> simp) ▸
          Subalgebra.algebraMap_mem _ _
    | add _ _ _ _ hx hy => rw [TrivSqZeroExt.inl_add]; exact add_mem hx hy
    | mul _ _ _ _ hx hy => rw [TrivSqZeroExt.inl_mul]; exact mul_mem hx hy
  intro x hx; rw [mem_dualSubalgebra] at hx
  exact (show x = TrivSqZeroExt.inl x.fst + (TrivSqZeroExt.inr (1 : R) : DualNumber R) •
      (TrivSqZeroExt.inl x.snd : DualNumber A) by ext <;> simp [one_smul]) ▸
    add_mem (hinl x.fst hx.1) (Subalgebra.smul_mem _ (hinl x.snd hx.2) _)

/-- *Generated-algebra test for infinitesimal freeness*: for `φ 1 = 1` and `φ' 1 = 0`, vanishing
of mixed ordinary and infinitesimal free cumulants on `G i` implies infinitesimal freeness of
`Algebra.adjoin R (G i)`. -/
theorem isInfinitesimalFree_adjoin_of_freeCumulant_eq_zero {φ φ' : A →ₗ[R] R}
    (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) {G : ι → Set A}
    (h : ∀ (n : ℕ) (a : Fin n → A) (ℓ : Fin n → ι), (∀ k, a k ∈ G (ℓ k)) → ∀ k k', ℓ k ≠ ℓ k' →
      freeCumulant φ a univ = 0 ∧ infFreeCumulant φ φ' a univ = 0) :
    IsInfinitesimalFree φ φ' fun i ↦ Algebra.adjoin R (G i) := by
  classical
  rw [isInfinitesimalFree_iff_dualMatrix hφ]; simp_rw [dualSubalgebra_adjoin_eq]
  refine isFreelyIndependent_adjoin_of_freeCumulant_eq_zero (dualMatrixFunctional_one hφ hφ') ?_
  intro n b ℓ hb k k' hkk'; choose a ha hba using fun j ↦ (Set.mem_image _ _ _).1 (hb j)
  have heq : freeCumulant (dualMatrixFunctional φ φ') b univ =
      freeCumulant (dualFunctionalPair φ φ') a univ := by
    rw [show b = (TrivSqZeroExt.inl : A → DualNumber A) ∘ a from funext fun j ↦ (hba j).symm,
      freeCumulant_eq_sum_mu_mul_partitionMoment, freeCumulant_eq_sum_mu_mul_partitionMoment]
    refine sum_congr rfl fun π _ ↦ congrArg _ (by
      rw [partitionMoment_def, partitionMoment_def]; refine prod_congr rfl fun B _ ↦ ?_
      have hp : (B.sort.map ((TrivSqZeroExt.inl : A → DualNumber A) ∘ a)).prod =
          (TrivSqZeroExt.inl (B.sort.map a).prod : DualNumber A) := by
        rw [← List.map_map]; exact (map_list_prod (TrivSqZeroExt.inlHom A A) (B.sort.map a)).symm
      rw [hp, dualMatrixFunctional_inl])
  have hz := h n a ℓ ha k k' hkk'; rw [heq]; ext <;> simp [hz.1, hz.2]

/-- *Février–Nica characterization for elements*: for `φ 1 = 1` and `φ' 1 = 0`, `c` is
infinitesimally free iff all mixed ordinary and infinitesimal free cumulants of `c` vanish. -/
theorem isInfinitesimalFreeElements_iff_freeCumulant_eq_zero {φ φ' : A →ₗ[R] R}
    (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) {c : ι → A} :
    IsInfinitesimalFreeElements φ φ' c ↔ ∀ (n : ℕ) (w : Fin n → ι), ∀ k k', w k ≠ w k' →
        freeCumulant φ (c ∘ w) univ = 0 ∧ infFreeCumulant φ φ' (c ∘ w) univ = 0 := by
  rw [isInfinitesimalFreeElements_iff]
  refine ⟨fun h n w k k' hkk' ↦ ⟨h.isFreelyIndependent.freeCumulant_eq_zero hφ
        (fun j _ ↦ Algebra.subset_adjoin rfl) (mem_univ k) (mem_univ k') hkk',
      h.infFreeCumulant_eq_zero hφ hφ' (fun j _ ↦ Algebra.subset_adjoin rfl)
        (mem_univ k) (mem_univ k') hkk'⟩,
    fun h ↦ isInfinitesimalFree_adjoin_of_freeCumulant_eq_zero hφ hφ' fun n a ℓ ha k k' hkk' ↦ ?_⟩
  obtain rfl : a = c ∘ ℓ := funext ha; exact h n ℓ k k' hkk'
end InfinitesimalAdjoin

/-! ### Convergence in infinitesimal moments -/

section InfinitesimalConvergence
variable {R S T ι κ : Type*} {A : T → Type*} {B C : Type*}
  [CommRing R] [TopologicalSpace R] [∀ t, Semiring (A t)] [∀ t, Algebra R (A t)]
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
  {φ : (t : T) → A t →ₗ[R] R} {a : (t : T) → ι → A t} {scale : T → R} {l : Filter T}
  {ψ ψ' : B →ₗ[R] R} {b : ι → B} {χ χ' : C →ₗ[R] R} {c : ι → C}

/-- Convergence in infinitesimal moments: word moments converge to `ψ`, and `scale t`-scaled
deviations from `ψ` converge to `ψ'`. -/
def TendstoInInfinitesimalMoments (φ : (t : T) → A t →ₗ[R] R) (a : (t : T) → ι → A t)
    (scale : T → R) (l : Filter T) (ψ ψ' : B →ₗ[R] R) (b : ι → B) : Prop :=
  TendstoInMoments φ a l ψ b ∧
    ∀ w : List ι, Tendsto (fun t ↦ scale t * (φ t (w.map (a t)).prod - ψ (w.map b).prod)) l
      (𝓝 (ψ' (w.map b).prod))

theorem tendstoInInfinitesimalMoments_def (φ : (t : T) → A t →ₗ[R] R)
    (a : (t : T) → ι → A t) (scale : T → R) (l : Filter T) (ψ ψ' : B →ₗ[R] R) (b : ι → B) :
    TendstoInInfinitesimalMoments φ a scale l ψ ψ' b = (TendstoInMoments φ a l ψ b ∧
      ∀ w : List ι, Tendsto (fun t ↦ scale t * (φ t (w.map (a t)).prod - ψ (w.map b).prod)) l
        (𝓝 (ψ' (w.map b).prod))) := by rfl

@[grind =]
theorem tendstoInInfinitesimalMoments_iff :
    TendstoInInfinitesimalMoments φ a scale l ψ ψ' b ↔ TendstoInMoments φ a l ψ b ∧
      ∀ w : List ι, Tendsto (fun t ↦ scale t * (φ t (w.map (a t)).prod - ψ (w.map b).prod)) l
        (𝓝 (ψ' (w.map b).prod)) := by rfl

namespace TendstoInInfinitesimalMoments
theorem tendstoInMoments (h : TendstoInInfinitesimalMoments φ a scale l ψ ψ' b) :
    TendstoInMoments φ a l ψ b := h.1

theorem mono_left (h : TendstoInInfinitesimalMoments φ a scale l ψ ψ' b) {l' : Filter T}
    (hl : l' ≤ l) : TendstoInInfinitesimalMoments φ a scale l' ψ ψ' b :=
  ⟨h.1.mono_left hl, fun w ↦ (h.2 w).mono_left hl⟩

theorem comp (h : TendstoInInfinitesimalMoments φ a scale l ψ ψ' b) (r : κ → ι) :
    TendstoInInfinitesimalMoments φ (fun t ↦ a t ∘ r) scale l ψ ψ' (b ∘ r) :=
  ⟨h.1.comp r, fun w ↦ by simpa only [List.map_map, Function.comp_def] using h.2 (w.map r)⟩

theorem comp_tendsto (h : TendstoInInfinitesimalMoments φ a scale l ψ ψ' b)
    {f : S → T} {l' : Filter S} (hf : Tendsto f l' l) :
    TendstoInInfinitesimalMoments (fun s ↦ φ (f s)) (fun s ↦ a (f s))
      (fun s ↦ scale (f s)) l' ψ ψ' b := ⟨h.1.comp_tendsto hf, fun w ↦ (h.2 w).comp hf⟩

theorem congr_limit (h : TendstoInInfinitesimalMoments φ a scale l ψ ψ' b)
    (e : jointDistribution ψ b = jointDistribution χ c)
    (e' : jointDistribution ψ' b = jointDistribution χ' c) :
    TendstoInInfinitesimalMoments φ a scale l χ χ' c := by
  refine ⟨h.1.congr_limit e, fun w ↦ ?_⟩
  rw [← jointDistribution_eq_iff.1 e w, ← jointDistribution_eq_iff.1 e' w]; exact h.2 w

theorem congr' (h : TendstoInInfinitesimalMoments φ a scale l ψ ψ' b)
    {D : T → Type*} [∀ t, Semiring (D t)] [∀ t, Algebra R (D t)]
    {φ₁ : (t : T) → D t →ₗ[R] R} {a₁ : (t : T) → ι → D t}
    (e : ∀ w : List ι, ∀ᶠ t in l, φ t (w.map (a t)).prod = φ₁ t (w.map (a₁ t)).prod) :
    TendstoInInfinitesimalMoments φ₁ a₁ scale l ψ ψ' b :=
  ⟨h.1.congr' e, fun w ↦ (h.2 w).congr' (by filter_upwards [e w] with t ht; rw [ht])⟩

theorem tendsto_jointDistribution [IsTopologicalSemiring R]
    (h : TendstoInInfinitesimalMoments φ a scale l ψ ψ' b) (p : FreeAlgebra R ι) :
    Tendsto (fun t ↦ jointDistribution (φ t) (a t) p) l (𝓝 (jointDistribution ψ b p)) :=
  h.1.tendsto_jointDistribution p

/-- Infinitesimal moment convergence implies convergence of scaled polynomial deviations. -/
theorem tendsto_infJointDistribution [IsTopologicalSemiring R]
    (h : TendstoInInfinitesimalMoments φ a scale l ψ ψ' b) (p : FreeAlgebra R ι) :
    Tendsto (fun t ↦ scale t * (jointDistribution (φ t) (a t) p - jointDistribution ψ b p)) l
      (𝓝 (jointDistribution ψ' b p)) := by
  classical
  rw [← (FreeAlgebra.basisFreeMonoid R ι).linearCombination_repr p,
    Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul, smul_eq_mul, ← sum_sub_distrib, mul_sum]
  refine tendsto_finsetSum _ fun w _ ↦ ?_
  have ht : (fun t ↦ scale t * ((FreeAlgebra.basisFreeMonoid R ι).repr p w *
        jointDistribution (φ t) (a t) (FreeAlgebra.basisFreeMonoid R ι w) -
      (FreeAlgebra.basisFreeMonoid R ι).repr p w *
        jointDistribution ψ b (FreeAlgebra.basisFreeMonoid R ι w))) = fun t ↦
      (FreeAlgebra.basisFreeMonoid R ι).repr p w *
        (scale t * (φ t (w.toList.map (a t)).prod - ψ (w.toList.map b).prod)) := by
    funext t; simp only [jointDistribution_basisFreeMonoid, ← mul_sub]; rw [mul_left_comm]
  rw [ht]
  simpa only [jointDistribution_basisFreeMonoid] using tendsto_const_nhds.mul (h.2 w.toList)

/-- Fixed polynomial substitutions preserve convergence in infinitesimal moments. -/
theorem subst [IsTopologicalSemiring R]
    (h : TendstoInInfinitesimalMoments φ a scale l ψ ψ' b) (p : κ → FreeAlgebra R ι) :
    TendstoInInfinitesimalMoments φ (fun t j ↦ FreeAlgebra.lift R (a t) (p j)) scale l
      ψ ψ' (fun j ↦ FreeAlgebra.lift R b (p j)) := by
  refine ⟨h.1.subst p, fun w ↦ ?_⟩; let q : FreeAlgebra R ι := (w.map p).prod
  have h1 (t : T) : φ t (w.map fun j ↦ FreeAlgebra.lift R (a t) (p j)).prod =
      jointDistribution (φ t) (a t) q := by simp [q, map_list_prod, List.map_map, Function.comp_def]
  have hq (g : B →ₗ[R] R) : g (w.map fun j ↦ FreeAlgebra.lift R b (p j)).prod =
      jointDistribution g b q := by simp [q, map_list_prod, List.map_map, Function.comp_def]
  simpa only [h1, hq ψ, hq ψ'] using h.tendsto_infJointDistribution q

/-- An infinitesimal moment limit determines a unique primary joint distribution. -/
theorem jointDistribution_eq [T2Space R] [l.NeBot]
    (h : TendstoInInfinitesimalMoments φ a scale l ψ ψ' b)
    (h' : TendstoInInfinitesimalMoments φ a scale l χ χ' c) :
    jointDistribution ψ b = jointDistribution χ c := h.1.jointDistribution_eq h'.1

/-- An infinitesimal moment limit determines a unique infinitesimal joint distribution. -/
theorem infJointDistribution_eq [T2Space R] [l.NeBot]
    (h : TendstoInInfinitesimalMoments φ a scale l ψ ψ' b)
    (h' : TendstoInInfinitesimalMoments φ a scale l χ χ' c) :
    jointDistribution ψ' b = jointDistribution χ' c :=
  jointDistribution_eq_iff.2 fun w ↦ tendsto_nhds_unique (h.2 w)
    (by simpa only [jointDistribution_eq_iff.1 (h.jointDistribution_eq h') w] using h'.2 w)

/-- Eventual normalization passes to the limiting primary functional. -/
theorem apply_one_eq_one [T2Space R] [l.NeBot]
    (h : TendstoInInfinitesimalMoments φ a scale l ψ ψ' b) (h1 : ∀ᶠ t in l, φ t 1 = 1) : ψ 1 = 1 :=
  tendsto_nhds_unique (by simpa only [List.map_nil, List.prod_nil] using
      (tendstoInMoments_iff.1 h.1) []) (tendsto_const_nhds.congr' (h1.mono fun _ ht ↦ ht.symm))

/-- Eventual normalization forces the limiting infinitesimal functional to vanish at `1`. -/
theorem apply'_one_eq_zero [T2Space R] [l.NeBot]
    (h : TendstoInInfinitesimalMoments φ a scale l ψ ψ' b) (h1 : ∀ᶠ t in l, φ t 1 = 1) :
    ψ' 1 = 0 :=
  tendsto_nhds_unique (by simpa only [List.map_nil, List.prod_nil] using h.2 [])
    (tendsto_const_nhds.congr' (h1.mono fun _ ht ↦ by simp [ht, h.apply_one_eq_one h1]))
end TendstoInInfinitesimalMoments

theorem tendstoInInfinitesimalMoments_comp_iff {r : κ → ι} (hr : Function.Surjective r) :
    TendstoInInfinitesimalMoments φ (fun t ↦ a t ∘ r) scale l ψ ψ' (b ∘ r) ↔
      TendstoInInfinitesimalMoments φ a scale l ψ ψ' b := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp r⟩
  simpa only [Function.comp_def, Function.surjInv_eq hr] using h.comp (Function.surjInv hr)

/-- A fixed family converges in infinitesimal moments to `(ψ, 0)` for any scaling `scale`. -/
theorem tendstoInInfinitesimalMoments_const (scale : T → R) (l : Filter T) (ψ : B →ₗ[R] R)
    (b : ι → B) : TendstoInInfinitesimalMoments (fun _ : T ↦ ψ) (fun _ ↦ b) scale l ψ 0 b :=
  ⟨tendstoInMoments_const l ψ b, fun _ ↦ by simp [tendsto_const_nhds]⟩

/-- Adding an `invScale t • ψ'` perturbation yields infinitesimal moment convergence to `(ψ, ψ')`
whenever `invScale t → 0` and `scale t * invScale t = 1` eventually. -/
theorem tendstoInInfinitesimalMoments_add_smul [IsTopologicalRing R] {invScale : T → R}
    (hinv : Tendsto invScale l (𝓝 0)) (hprod : ∀ᶠ t in l, scale t * invScale t = 1)
    (ψ ψ' : B →ₗ[R] R) (b : ι → B) :
    TendstoInInfinitesimalMoments (fun t ↦ ψ + invScale t • ψ') (fun _ ↦ b) scale l ψ ψ' b := by
  rw [tendstoInInfinitesimalMoments_iff, tendstoInMoments_iff]
  refine ⟨fun w ↦ ?_, fun w ↦ tendsto_const_nhds.congr' (hprod.mono fun t ht ↦ ?_)⟩
  · simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, zero_mul, add_zero] using
      (tendsto_const_nhds.add (hinv.mul tendsto_const_nhds) :
        Tendsto (fun t ↦ ψ (w.map b).prod + invScale t * ψ' (w.map b).prod) l
          (𝓝 (ψ (w.map b).prod + 0 * ψ' (w.map b).prod)))
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [← mul_assoc, ht, one_mul]
section Star
variable [∀ t, StarRing (A t)] [StarRing B]
/-- For selfadjoint families, infinitesimal moment convergence implies `*`-moment convergence. -/
theorem TendstoInInfinitesimalMoments.tendstoInStarMoments_of_isSelfAdjoint
    (h : TendstoInInfinitesimalMoments φ a scale l ψ ψ' b) (ha : ∀ t i, IsSelfAdjoint (a t i))
    (hb : ∀ i, IsSelfAdjoint (b i)) : TendstoInStarMoments φ a l ψ b :=
  (tendstoInStarMoments_iff_tendstoInMoments_of_isSelfAdjoint ha hb).2 h.1

/-- For selfadjoint families, infinitesimal moment convergence of `(a, a^*)` coincides with
ordinary infinitesimal moment convergence of `a`. -/
theorem tendstoInInfinitesimalMoments_withStar_iff_of_isSelfAdjoint
    (ha : ∀ t i, IsSelfAdjoint (a t i)) (hb : ∀ i, IsSelfAdjoint (b i)) :
    TendstoInInfinitesimalMoments φ (fun t ↦ StarPolynomial.withStar (a t)) scale l ψ ψ'
        (StarPolynomial.withStar b) ↔ TendstoInInfinitesimalMoments φ a scale l ψ ψ' b := by
  simp only [StarPolynomial.withStar_eq_comp_fst (ha _), StarPolynomial.withStar_eq_comp_fst hb]
  exact tendstoInInfinitesimalMoments_comp_iff Prod.fst_surjective
end Star
end InfinitesimalConvergence

/-! ### Existence and uniqueness of limiting functionals on `FreeAlgebra R ι` -/

section LimitConstruction
private theorem constr_freeMonoid_word {R ι : Type*} [CommSemiring R] (m : List ι → R)
    (w : List ι) : ((FreeAlgebra.basisFreeMonoid R ι).constr R fun u ↦ m u.toList)
      (w.map (FreeAlgebra.ι R)).prod = m w := by
  rw [show (w.map (FreeAlgebra.ι R)).prod =
    FreeAlgebra.basisFreeMonoid R ι (FreeMonoid.ofList w) by simp [basisFreeMonoid_apply]]
  exact (FreeAlgebra.basisFreeMonoid R ι).constr_basis R (fun u ↦ m u.toList) _

/-- Convergent word moments construct a unique limiting functional on `FreeAlgebra R ι`. -/
theorem existsUnique_tendstoInMoments {R T ι : Type*} {A : T → Type*} [CommSemiring R]
    [TopologicalSpace R] [T2Space R] [∀ t, Semiring (A t)] [∀ t, Algebra R (A t)]
    {φ : (t : T) → A t →ₗ[R] R} {a : (t : T) → ι → A t} {l : Filter T} [l.NeBot]
    (hm : ∀ w : List ι, ∃ z : R, Tendsto (fun t ↦ φ t (w.map (a t)).prod) l (𝓝 z)) :
    ∃! ψ : FreeAlgebra R ι →ₗ[R] R, TendstoInMoments φ a l ψ (FreeAlgebra.ι R) := by
  classical
  choose m hm using hm
  let ψ := (FreeAlgebra.basisFreeMonoid R ι).constr R fun w ↦ m w.toList
  have hψ : TendstoInMoments φ a l ψ (FreeAlgebra.ι R) :=
    tendstoInMoments_iff.2 fun w ↦ by rw [constr_freeMonoid_word m w]; exact hm w
  exact ⟨ψ, hψ, fun χ hχ ↦ by simpa only [jointDistribution_ι] using hχ.jointDistribution_eq hψ⟩

/-- Convergent word moments and scaled deviations construct a unique limiting pair `(ψ, ψ')` on
`FreeAlgebra R ι`. -/
theorem existsUnique_tendstoInInfinitesimalMoments {R T ι : Type*} {A : T → Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] [∀ t, Semiring (A t)] [∀ t, Algebra R (A t)]
    {φ : (t : T) → A t →ₗ[R] R} {a : (t : T) → ι → A t} {scale : T → R} {l : Filter T} [l.NeBot]
    (hm : ∀ w : List ι, ∃ z z' : R, Tendsto (fun t ↦ φ t (w.map (a t)).prod) l (𝓝 z) ∧
      Tendsto (fun t ↦ scale t * (φ t (w.map (a t)).prod - z)) l (𝓝 z')) :
    ∃! p : (FreeAlgebra R ι →ₗ[R] R) × (FreeAlgebra R ι →ₗ[R] R),
      TendstoInInfinitesimalMoments φ a scale l p.1 p.2 (FreeAlgebra.ι R) := by
  classical
  choose z z' hz hz' using hm
  let ψ := (FreeAlgebra.basisFreeMonoid R ι).constr R fun w ↦ z w.toList
  let ψ' := (FreeAlgebra.basisFreeMonoid R ι).constr R fun w ↦ z' w.toList
  have hp : TendstoInInfinitesimalMoments φ a scale l ψ ψ' (FreeAlgebra.ι R) :=
    ⟨tendstoInMoments_iff.2 fun w ↦ by rw [constr_freeMonoid_word z w]; exact hz w,
      fun w ↦ by rw [constr_freeMonoid_word z w, constr_freeMonoid_word z' w]; exact hz' w⟩
  refine ⟨(ψ, ψ'), hp, fun q hq ↦ ?_⟩
  ext1
  · simpa only [jointDistribution_ι] using hq.jointDistribution_eq hp
  · simpa only [jointDistribution_ι] using hq.infJointDistribution_eq hp

/-- Under eventual normalization `φ t 1 = 1`, the unique limiting pair `(ψ, ψ')` satisfies
`ψ 1 = 1` and `ψ' 1 = 0`. -/
theorem existsUnique_tendstoInInfinitesimalMoments_normalized {R T ι : Type*} {A : T → Type*}
    [CommRing R] [TopologicalSpace R] [T2Space R] [∀ t, Semiring (A t)] [∀ t, Algebra R (A t)]
    {φ : (t : T) → A t →ₗ[R] R} {a : (t : T) → ι → A t} {scale : T → R} {l : Filter T} [l.NeBot]
    (h1 : ∀ᶠ t in l, φ t 1 = 1) (hm : ∀ w : List ι, ∃ z z' : R,
      Tendsto (fun t ↦ φ t (w.map (a t)).prod) l (𝓝 z) ∧
      Tendsto (fun t ↦ scale t * (φ t (w.map (a t)).prod - z)) l (𝓝 z')) :
    ∃! p : (FreeAlgebra R ι →ₗ[R] R) × (FreeAlgebra R ι →ₗ[R] R),
      TendstoInInfinitesimalMoments φ a scale l p.1 p.2 (FreeAlgebra.ι R) ∧
      p.1 1 = 1 ∧ p.2 1 = 0 := by
  obtain ⟨p, hp, huniq⟩ := existsUnique_tendstoInInfinitesimalMoments hm
  exact ⟨p, ⟨hp, hp.apply_one_eq_one h1, hp.apply'_one_eq_zero h1⟩, fun q hq ↦ huniq q hq.1⟩
end LimitConstruction
/-! ### Asymptotic freeness and asymptotic infinitesimal freeness -/
section AsymptoticFreeness
section Semiring
universe uR uT uι uA
variable {R : Type uR} {T : Type uT} {ι : Type uι} {A : T → Type uA}
  [CommSemiring R] [TopologicalSpace R] [∀ t, Semiring (A t)] [∀ t, Algebra R (A t)]
  {φ : (t : T) → A t →ₗ[R] R} {a : (t : T) → ι → A t} {l : Filter T}

/-- `a` is *asymptotically freely independent* along `l` for `φ`. -/
def IsAsymptoticallyFree (φ : (t : T) → A t →ₗ[R] R) (a : (t : T) → ι → A t) (l : Filter T) :
    Prop := ∃ ψ : FreeAlgebra R ι →ₗ[R] R, ψ 1 = 1 ∧
  IsFreelyIndependentElements ψ (FreeAlgebra.ι R) ∧ TendstoInMoments φ a l ψ (FreeAlgebra.ι R)

theorem isAsymptoticallyFree_def (φ : (t : T) → A t →ₗ[R] R) (a : (t : T) → ι → A t)
    (l : Filter T) : IsAsymptoticallyFree φ a l = (∃ ψ : FreeAlgebra R ι →ₗ[R] R, ψ 1 = 1 ∧
      IsFreelyIndependentElements ψ (FreeAlgebra.ι R) ∧
      TendstoInMoments φ a l ψ (FreeAlgebra.ι R)) := by rfl

theorem isAsymptoticallyFree_iff : IsAsymptoticallyFree φ a l ↔ ∃ ψ : FreeAlgebra R ι →ₗ[R] R,
    ψ 1 = 1 ∧ IsFreelyIndependentElements ψ (FreeAlgebra.ι R) ∧
      TendstoInMoments φ a l ψ (FreeAlgebra.ι R) := by rfl

/-- Moment convergence to a normalized freely independent family implies asymptotic freeness. -/
theorem isAsymptoticallyFree_of_tendstoInMoments {B : Type*} [Semiring B] [Algebra R B]
    {ψ : B →ₗ[R] R} {b : ι → B} (h1 : ψ 1 = 1) (hfree : IsFreelyIndependentElements ψ b)
    (htend : TendstoInMoments φ a l ψ b) : IsAsymptoticallyFree φ a l :=
  ⟨jointDistribution ψ b, by simp [h1], (isFreelyIndependentElements_jointDistribution_iff ψ b).2
    hfree, htend.congr_limit (jointDistribution_ι (jointDistribution ψ b)).symm⟩

theorem IsAsymptoticallyFree.mono_left (h : IsAsymptoticallyFree φ a l) {l' : Filter T}
    (hl : l' ≤ l) : IsAsymptoticallyFree φ a l' :=
  let ⟨ψ, h1, hfree, htend⟩ := h; ⟨ψ, h1, hfree, htend.mono_left hl⟩

theorem IsAsymptoticallyFree.comp (h : IsAsymptoticallyFree φ a l) {κ : Type*} {e : κ → ι}
    (he : Function.Injective e) : IsAsymptoticallyFree φ (fun t ↦ a t ∘ e) l :=
  let ⟨_, h1, hfree, htend⟩ := h
  isAsymptoticallyFree_of_tendstoInMoments h1 (hfree.comp he) (htend.comp e)

theorem IsAsymptoticallyFree.comp_tendsto (h : IsAsymptoticallyFree φ a l) {S : Type*}
    {f : S → T} {l' : Filter S} (hf : Tendsto f l' l) :
    IsAsymptoticallyFree (fun s ↦ φ (f s)) (fun s ↦ a (f s)) l' :=
  let ⟨ψ, h1, hfree, htend⟩ := h; ⟨ψ, h1, hfree, htend.comp_tendsto hf⟩

theorem IsAsymptoticallyFree.congr' (h : IsAsymptoticallyFree φ a l) {D : T → Type*}
    [∀ t, Semiring (D t)] [∀ t, Algebra R (D t)] {φ₁ : (t : T) → D t →ₗ[R] R}
    {a₁ : (t : T) → ι → D t}
    (e : ∀ w : List ι, ∀ᶠ t in l, φ t (w.map (a t)).prod = φ₁ t (w.map (a₁ t)).prod) :
    IsAsymptoticallyFree φ₁ a₁ l :=
  let ⟨ψ, h1, hfree, htend⟩ := h; ⟨ψ, h1, hfree, htend.congr' e⟩

/-- Over a Hausdorff scalar semiring, any normalized subsingleton family with convergent moments
is asymptotically free. -/
theorem isAsymptoticallyFree_of_subsingleton [Subsingleton ι] [T2Space R] [l.NeBot]
    (h1 : ∀ᶠ t in l, φ t 1 = 1)
    (hm : ∀ w : List ι, ∃ z : R, Tendsto (fun t ↦ φ t (w.map (a t)).prod) l (𝓝 z)) :
    IsAsymptoticallyFree φ a l := by
  obtain ⟨ψ, hψ, -⟩ := existsUnique_tendstoInMoments hm
  have hlim : Tendsto (fun t ↦ φ t 1) l (𝓝 (ψ 1)) := by
    simpa only [List.map_nil, List.prod_nil] using (tendstoInMoments_iff.1 hψ) []
  exact ⟨ψ, tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (h1.mono fun _ ht ↦ ht.symm)),
    isFreelyIndependentElements_of_subsingleton ψ _, hψ⟩
end Semiring
section Ring
universe uR uT uι uA
variable {R : Type uR} {T : Type uT} {ι : Type uι} {A : T → Type uA}
  [CommRing R] [TopologicalSpace R] [∀ t, Semiring (A t)] [∀ t, Algebra R (A t)]
  {φ : (t : T) → A t →ₗ[R] R} {a : (t : T) → ι → A t} {scale : T → R} {l : Filter T}

/-- Asymptotic freeness is equivalent to moment convergence to a normalized freely independent
family in some unital `R`-algebra `B`. -/
theorem isAsymptoticallyFree_iff_exists_algebra : IsAsymptoticallyFree φ a l ↔
    ∃ (B : Type (max uR uι)) (_ : Ring B) (_ : Algebra R B) (ψ : B →ₗ[R] R) (b : ι → B),
      ψ 1 = 1 ∧ IsFreelyIndependentElements ψ b ∧ TendstoInMoments φ a l ψ b :=
  ⟨fun ⟨ψ, h1, hfree, htend⟩ ↦ ⟨FreeAlgebra R ι, inferInstance, inferInstance, ψ, FreeAlgebra.ι R,
      h1, hfree, htend⟩,
    fun ⟨_, _, _, _, _, h1, hfree, htend⟩ ↦ isAsymptoticallyFree_of_tendstoInMoments h1 hfree htend⟩

/-- `a` is *asymptotically infinitesimally freely independent* along `l` with scale `scale`. -/
def IsAsymptoticallyInfinitesimallyFree (φ : (t : T) → A t →ₗ[R] R) (a : (t : T) → ι → A t)
    (scale : T → R) (l : Filter T) : Prop := ∃ ψ ψ' : FreeAlgebra R ι →ₗ[R] R,
  ψ 1 = 1 ∧ ψ' 1 = 0 ∧ IsInfinitesimalFreeElements ψ ψ' (FreeAlgebra.ι R) ∧
  TendstoInInfinitesimalMoments φ a scale l ψ ψ' (FreeAlgebra.ι R)

theorem isAsymptoticallyInfinitesimallyFree_def (φ : (t : T) → A t →ₗ[R] R)
    (a : (t : T) → ι → A t) (scale : T → R) (l : Filter T) :
    IsAsymptoticallyInfinitesimallyFree φ a scale l = (∃ ψ ψ' : FreeAlgebra R ι →ₗ[R] R, ψ 1 = 1 ∧
      ψ' 1 = 0 ∧ IsInfinitesimalFreeElements ψ ψ' (FreeAlgebra.ι R) ∧
      TendstoInInfinitesimalMoments φ a scale l ψ ψ' (FreeAlgebra.ι R)) := by rfl

theorem isAsymptoticallyInfinitesimallyFree_iff : IsAsymptoticallyInfinitesimallyFree φ a scale l ↔
    ∃ ψ ψ' : FreeAlgebra R ι →ₗ[R] R, ψ 1 = 1 ∧ ψ' 1 = 0 ∧
      IsInfinitesimalFreeElements ψ ψ' (FreeAlgebra.ι R) ∧
      TendstoInInfinitesimalMoments φ a scale l ψ ψ' (FreeAlgebra.ι R) := by rfl

/-- Asymptotically infinitesimally free families are asymptotically free. -/
theorem IsAsymptoticallyInfinitesimallyFree.isAsymptoticallyFree
    (h : IsAsymptoticallyInfinitesimallyFree φ a scale l) : IsAsymptoticallyFree φ a l :=
  let ⟨ψ, _, h1, _, hfree, htend⟩ := h; ⟨ψ, h1, hfree.isFreelyIndependentElements, htend.1⟩

/-- Infinitesimal moment convergence to an infinitesimally free family in any unital `R`-algebra
implies asymptotic infinitesimal freeness. -/
theorem isAsymptoticallyInfinitesimallyFree_of_tendstoInInfinitesimalMoments
    {B : Type*} [Semiring B] [Algebra R B] {ψ ψ' : B →ₗ[R] R} {b : ι → B}
    (h1 : ψ 1 = 1) (h1' : ψ' 1 = 0) (hfree : IsInfinitesimalFreeElements ψ ψ' b)
    (htend : TendstoInInfinitesimalMoments φ a scale l ψ ψ' b) :
    IsAsymptoticallyInfinitesimallyFree φ a scale l :=
  ⟨jointDistribution ψ b, jointDistribution ψ' b, by simp [h1], by simp [h1'],
    (isInfinitesimalFreeElements_jointDistribution_iff ψ ψ' b).2 hfree, htend.congr_limit
      (jointDistribution_ι (jointDistribution ψ b)).symm
      (jointDistribution_ι (jointDistribution ψ' b)).symm⟩

/-- Asymptotic infinitesimal freeness is equivalent to infinitesimal moment convergence to an
infinitesimally free family in some unital `R`-algebra `B`. -/
theorem isAsymptoticallyInfinitesimallyFree_iff_exists_algebra :
    IsAsymptoticallyInfinitesimallyFree φ a scale l ↔
      ∃ (B : Type (max uR uι)) (_ : Ring B) (_ : Algebra R B) (ψ ψ' : B →ₗ[R] R) (b : ι → B),
        ψ 1 = 1 ∧ ψ' 1 = 0 ∧ IsInfinitesimalFreeElements ψ ψ' b ∧
          TendstoInInfinitesimalMoments φ a scale l ψ ψ' b :=
  ⟨fun ⟨ψ, ψ', h1, h1', hfree, htend⟩ ↦ ⟨FreeAlgebra R ι, inferInstance, inferInstance, ψ, ψ',
      FreeAlgebra.ι R, h1, h1', hfree, htend⟩, fun ⟨_, _, _, _, _, _, h1, h1', hfree, htend⟩ ↦
      isAsymptoticallyInfinitesimallyFree_of_tendstoInInfinitesimalMoments h1 h1' hfree htend⟩

theorem IsAsymptoticallyInfinitesimallyFree.mono_left
    (h : IsAsymptoticallyInfinitesimallyFree φ a scale l) {l' : Filter T} (hl : l' ≤ l) :
    IsAsymptoticallyInfinitesimallyFree φ a scale l' :=
  let ⟨ψ, ψ', h1, h1', hfree, htend⟩ := h; ⟨ψ, ψ', h1, h1', hfree, htend.mono_left hl⟩

theorem IsAsymptoticallyInfinitesimallyFree.comp
    (h : IsAsymptoticallyInfinitesimallyFree φ a scale l) {κ : Type*} {e : κ → ι}
    (he : Function.Injective e) : IsAsymptoticallyInfinitesimallyFree φ (fun t ↦ a t ∘ e) scale l :=
  let ⟨_, _, h1, h1', hfree, htend⟩ := h
  isAsymptoticallyInfinitesimallyFree_of_tendstoInInfinitesimalMoments h1 h1' (hfree.comp he)
    (htend.comp e)

theorem IsAsymptoticallyInfinitesimallyFree.comp_tendsto
    (h : IsAsymptoticallyInfinitesimallyFree φ a scale l) {S : Type*} {f : S → T} {l' : Filter S}
    (hf : Tendsto f l' l) : IsAsymptoticallyInfinitesimallyFree (fun s ↦ φ (f s))
      (fun s ↦ a (f s)) (fun s ↦ scale (f s)) l' :=
  let ⟨ψ, ψ', h1, h1', hfree, htend⟩ := h; ⟨ψ, ψ', h1, h1', hfree, htend.comp_tendsto hf⟩

theorem IsAsymptoticallyInfinitesimallyFree.congr'
    (h : IsAsymptoticallyInfinitesimallyFree φ a scale l) {D : T → Type*} [∀ t, Semiring (D t)]
    [∀ t, Algebra R (D t)] {φ₁ : (t : T) → D t →ₗ[R] R} {a₁ : (t : T) → ι → D t}
    (e : ∀ w : List ι, ∀ᶠ t in l, φ t (w.map (a t)).prod = φ₁ t (w.map (a₁ t)).prod) :
    IsAsymptoticallyInfinitesimallyFree φ₁ a₁ scale l :=
  let ⟨ψ, ψ', h1, h1', hfree, htend⟩ := h; ⟨ψ, ψ', h1, h1', hfree, htend.congr' e⟩

/-- Over a Hausdorff scalar ring, any normalized subsingleton family with convergent moments and
scaled deviations is asymptotically infinitesimally free. -/
theorem isAsymptoticallyInfinitesimallyFree_of_subsingleton [Subsingleton ι] [T2Space R]
    [l.NeBot] (h1 : ∀ᶠ t in l, φ t 1 = 1)
    (hm : ∀ w : List ι, ∃ z z' : R, Tendsto (fun t ↦ φ t (w.map (a t)).prod) l (𝓝 z) ∧
      Tendsto (fun t ↦ scale t * (φ t (w.map (a t)).prod - z)) l (𝓝 z')) :
    IsAsymptoticallyInfinitesimallyFree φ a scale l := by
  obtain ⟨⟨ψ, ψ'⟩, ⟨htend, hψ1, hψ'1⟩, -⟩ :=
    existsUnique_tendstoInInfinitesimalMoments_normalized h1 hm
  exact ⟨ψ, ψ', hψ1, hψ'1, isInfinitesimalFreeElements_of_subsingleton hψ1 _, htend⟩
end Ring
end AsymptoticFreeness
/-! ### Noncrossing moment–cumulant convergence criteria -/
section NoncrossingCriteria
section BlockSums
variable {R ι α : Type*}
/-- Monochromatic block weight for `w : α → ι` from `κ : ι → ℕ → R`. -/
noncomputable def ncBlockCumulant [Zero R] [LinearOrder α] (κ : ι → ℕ → R) (w : α → ι)
    (B : Finset α) : R := by
  classical
  exact if hB : B.Nonempty ∧ ∀ u ∈ B, ∀ v ∈ B, w u = w v then κ (w (B.min' hB.1)) #B else 0

theorem ncBlockCumulant_def [Zero R] [LinearOrder α] (κ : ι → ℕ → R) (w : α → ι) (B : Finset α) :
    ncBlockCumulant κ w B = (by
      classical
      exact if hB : B.Nonempty ∧ ∀ u ∈ B, ∀ v ∈ B, w u = w v
        then κ (w (B.min' hB.1)) #B else 0) := by rfl

@[simp] theorem ncBlockCumulant_empty [Zero R] [LinearOrder α] (κ : ι → ℕ → R) (w : α → ι) :
    ncBlockCumulant κ w ∅ = 0 := by classical rw [ncBlockCumulant_def]; simp

theorem ncBlockCumulant_of_forall_eq [Zero R] [LinearOrder α] (κ : ι → ℕ → R) (w : α → ι)
    {B : Finset α} (hB : B.Nonempty) (hw : ∀ u ∈ B, ∀ v ∈ B, w u = w v) :
    ncBlockCumulant κ w B = κ (w (B.min' hB)) #B := by
  classical rw [ncBlockCumulant_def]; exact dite_eq_left ⟨hB, hw⟩

theorem ncBlockCumulant_of_eq [Zero R] [LinearOrder α] (κ : ι → ℕ → R) (w : α → ι) {B : Finset α}
    (hB : B.Nonempty) {i : ι} (hw : ∀ u ∈ B, w u = i) : ncBlockCumulant κ w B = κ i #B :=
  (ncBlockCumulant_of_forall_eq κ w hB fun u hu v hv ↦ (hw u hu).trans (hw v hv).symm).trans
    (by rw [hw _ (B.min'_mem hB)])

private theorem ncBlockCumulant_eq_zero_of_not [Zero R] [LinearOrder α] (κ : ι → ℕ → R)
    (w : α → ι) {B : Finset α} (hnot : ¬(B.Nonempty ∧ ∀ u ∈ B, ∀ v ∈ B, w u = w v)) :
    ncBlockCumulant κ w B = 0 := by classical rw [ncBlockCumulant_def]; exact dite_eq_right hnot

theorem ncBlockCumulant_eq_zero [Zero R] [LinearOrder α] (κ : ι → ℕ → R) (w : α → ι)
    {B : Finset α} {u v : α} (hu : u ∈ B) (hv : v ∈ B) (huv : w u ≠ w v) :
    ncBlockCumulant κ w B = 0 := ncBlockCumulant_eq_zero_of_not κ w fun ⟨_, h⟩ ↦ huv (h u hu v hv)

theorem ncBlockCumulant_univ_of_forall_eq [Zero R] {n : ℕ} (hn : 1 ≤ n) (κ : ι → ℕ → R)
    {w : Fin n → ι} (hw : ∀ k k', w k = w k') : ncBlockCumulant κ w univ = κ (w ⟨0, hn⟩) n := by
  have hu : (univ : Finset (Fin n)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩
  rw [ncBlockCumulant_of_forall_eq κ w hu (fun u _ v _ ↦ hw u v), card_univ, Fintype.card_fin,
    hw (univ.min' hu) ⟨0, hn⟩]

theorem ncBlockCumulant_univ_eq_zero [Zero R] {n : ℕ} (κ : ι → ℕ → R) {w : Fin n → ι}
    {k k' : Fin n} (hkk' : w k ≠ w k') : ncBlockCumulant κ w univ = 0 :=
  ncBlockCumulant_eq_zero κ w (mem_univ k) (mem_univ k') hkk'

theorem ncBlockCumulant_univ_eq_ite [Zero R] [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n) (κ : ι → ℕ → R)
    (w : Fin n → ι) :
    ncBlockCumulant κ w univ = if ∀ k k', w k = w k' then κ (w ⟨0, hn⟩) n else 0 := by
  by_cases hw : ∀ k k', w k = w k'
  · rw [ite_eq_left hw, ncBlockCumulant_univ_of_forall_eq hn κ hw]
  · rw [ite_eq_right hw]; push Not at hw; obtain ⟨k, k', hkk'⟩ := hw
    exact ncBlockCumulant_univ_eq_zero κ hkk'

/-- Noncrossing moment sum `∑_{σ ∈ NC(q)} ∏_{B ∈ σ} ncBlockCumulant κ w B`. -/
noncomputable def ncFreeMomentSum [CommSemiring R] {q : ℕ} (κ : ι → ℕ → R) (w : Fin q → ι) : R :=
  ∑ σ : NoncrossingPartition (univ : Finset (Fin q)), ∏ B ∈ σ.1.parts, ncBlockCumulant κ w B

theorem ncFreeMomentSum_def [CommSemiring R] {q : ℕ} (κ : ι → ℕ → R) (w : Fin q → ι) :
    ncFreeMomentSum κ w = ∑ σ : NoncrossingPartition (univ : Finset (Fin q)),
      ∏ B ∈ σ.1.parts, ncBlockCumulant κ w B := by rfl

/-- Infinitesimal noncrossing moment sum `∑_{σ ∈ NC(q)} infPartitionEval (ncBlockCumulant κ w)
(ncBlockCumulant κ' w) σ.1`. -/
noncomputable def ncInfFreeMomentSum [CommSemiring R] {q : ℕ} (κ κ' : ι → ℕ → R)
    (w : Fin q → ι) : R :=
  ∑ σ : NoncrossingPartition (univ : Finset (Fin q)),
    infPartitionEval (ncBlockCumulant κ w) (ncBlockCumulant κ' w) σ.1

theorem ncInfFreeMomentSum_def [CommSemiring R] {q : ℕ} (κ κ' : ι → ℕ → R) (w : Fin q → ι) :
    ncInfFreeMomentSum κ κ' w = ∑ σ : NoncrossingPartition (univ : Finset (Fin q)),
      infPartitionEval (ncBlockCumulant κ w) (ncBlockCumulant κ' w) σ.1 := by rfl

private theorem sum_filter_monochromatic_eq [AddCommMonoid R] [DecidableEq ι] {q : ℕ}
    (w : Fin q → ι) (F : NoncrossingPartition (univ : Finset (Fin q)) → R)
    (h0 : ∀ σ, ∀ B ∈ σ.1.parts, ∀ u ∈ B, ∀ v ∈ B, w u ≠ w v → F σ = 0) :
    ∑ σ : NoncrossingPartition (univ : Finset (Fin q)), F σ = ∑ σ : NoncrossingPartition
        (univ : Finset (Fin q)) with ∀ B ∈ σ.1.parts, ∀ u ∈ B, ∀ v ∈ B, w u = w v, F σ := by
  have hz : ∑ σ ∈ univ.filter (fun σ : NoncrossingPartition (univ : Finset (Fin q)) ↦
      ¬∀ B ∈ σ.1.parts, ∀ u ∈ B, ∀ v ∈ B, w u = w v), F σ = 0 := sum_eq_zero fun σ hσ ↦ by
    have hn := (mem_filter.1 hσ).2; push Not at hn
    obtain ⟨B, hB, u, hu, v, hv, huv⟩ := hn; exact h0 σ B hB u hu v hv huv
  rw [← sum_filter_add_sum_filter_not univ (fun σ : NoncrossingPartition _ ↦
    ∀ B ∈ σ.1.parts, ∀ u ∈ B, ∀ v ∈ B, w u = w v), hz, add_zero]

/-- Filtered-sum presentation of `ncFreeMomentSum` over monochromatic partitions. -/
theorem ncFreeMomentSum_eq_sum_filter [CommSemiring R] [DecidableEq ι] {q : ℕ}
    (κ : ι → ℕ → R) (w : Fin q → ι) : ncFreeMomentSum κ w = ∑ σ : NoncrossingPartition
        (univ : Finset (Fin q)) with ∀ B ∈ σ.1.parts, ∀ u ∈ B, ∀ v ∈ B, w u = w v,
      ∏ B ∈ σ.1.parts, if hB : B.Nonempty then κ (w (B.min' hB)) #B else 0 := by
  rw [ncFreeMomentSum_def, sum_filter_monochromatic_eq w _
    fun σ B hB u hu v hv huv ↦ prod_eq_zero hB (ncBlockCumulant_eq_zero κ w hu hv huv)]
  refine sum_congr rfl fun σ hσ ↦ prod_congr rfl fun B hB ↦ ?_
  have hBne := σ.1.nonempty_of_mem_parts hB
  rw [ncBlockCumulant_of_forall_eq κ w hBne ((mem_filter.1 hσ).2 B hB), dite_eq_left hBne]

/-- Filtered-sum presentation of `ncInfFreeMomentSum` over monochromatic partitions. -/
theorem ncInfFreeMomentSum_eq_sum_filter [CommSemiring R] [DecidableEq ι] {q : ℕ}
    (κ κ' : ι → ℕ → R) (w : Fin q → ι) : ncInfFreeMomentSum κ κ' w = ∑ σ : NoncrossingPartition
        (univ : Finset (Fin q)) with ∀ B ∈ σ.1.parts, ∀ u ∈ B, ∀ v ∈ B, w u = w v,
      infPartitionEval (fun B ↦ if hB : B.Nonempty then κ (w (B.min' hB)) #B else 0)
        (fun B ↦ if hB : B.Nonempty then κ' (w (B.min' hB)) #B else 0) σ.1 := by
  rw [ncInfFreeMomentSum_def, sum_filter_monochromatic_eq w _ fun σ B₀ hB₀ u hu v hv huv ↦ ?_]
  · refine sum_congr rfl fun σ hσ ↦ ?_; rw [infPartitionEval_def, infPartitionEval_def]
    refine sum_congr rfl fun V hV ↦ ?_; have hVne := σ.1.nonempty_of_mem_parts hV
    rw [ncBlockCumulant_of_forall_eq κ' w hVne ((mem_filter.1 hσ).2 V hV), dite_eq_left hVne]
    refine congrArg _ (prod_congr rfl fun B hB ↦ ?_)
    have hBn := σ.1.nonempty_of_mem_parts (mem_of_mem_erase hB)
    rw [ncBlockCumulant_of_forall_eq κ w hBn ((mem_filter.1 hσ).2 B (mem_of_mem_erase hB)),
      dite_eq_left hBn]
  · rw [infPartitionEval_def]; exact sum_eq_zero fun V _ ↦ by
      by_cases hV : V = B₀
      · subst hV; rw [ncBlockCumulant_eq_zero κ' w hu hv huv, zero_mul]
      · rw [prod_eq_zero (mem_erase.2 ⟨Ne.symm hV, hB₀⟩) (ncBlockCumulant_eq_zero κ w hu hv huv),
          mul_zero]
end BlockSums

section TransportHelpers
private def univSubsetOrderIso {α : Type*} [LinearOrder α] (X : Finset α) :
    ↥(univ : Finset (Fin #X)) ≃o ↥X where
  toFun u := X.orderIsoOfFin rfl u.1
  invFun x := ⟨(X.orderIsoOfFin rfl).symm x, mem_univ _⟩
  left_inv u := Subtype.ext ((X.orderIsoOfFin rfl).symm_apply_apply u.1)
  right_inv x := (X.orderIsoOfFin rfl).apply_symm_apply x
  map_rel_iff' := (X.orderIsoOfFin rfl).map_rel_iff

private theorem ncBlockCumulant_image_orderEmbOfFin {R ι α : Type*} [Zero R] [LinearOrder α]
    (κ : ι → ℕ → R) {X : Finset α} (w : α → ι) (B : Finset (Fin #X)) :
    ncBlockCumulant κ w (B.image (X.orderEmbOfFin rfl)) =
      ncBlockCumulant κ (w ∘ X.orderEmbOfFin rfl) B := by
  classical
  by_cases hB : B.Nonempty ∧ ∀ u ∈ B, ∀ v ∈ B,
      w (X.orderEmbOfFin rfl u) = w (X.orderEmbOfFin rfl v)
  · have hBim : (B.image (X.orderEmbOfFin rfl)).Nonempty := hB.1.image _
    have hwim : ∀ u ∈ B.image (X.orderEmbOfFin rfl),
        ∀ v ∈ B.image (X.orderEmbOfFin rfl), w u = w v := fun u hu v hv ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hu; obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
      exact hB.2 x hx y hy
    rw [ncBlockCumulant_of_forall_eq κ w hBim hwim,
      ncBlockCumulant_of_forall_eq κ (w ∘ X.orderEmbOfFin rfl) hB.1 hB.2,
      card_image_of_injective B (X.orderEmbOfFin rfl).injective]
    obtain ⟨x, hx, hxmin⟩ := mem_image.1 ((B.image (X.orderEmbOfFin rfl)).min'_mem hBim)
    exact congrArg (fun i ↦ κ i #B) (hxmin ▸ hB.2 x hx (B.min' hB.1) (B.min'_mem hB.1))
  · exact (ncBlockCumulant_eq_zero_of_not κ w fun ⟨hBim, hwim⟩ ↦ hB ⟨hBim.of_image,
        fun x hx y hy ↦ hwim _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)⟩).trans
      (ncBlockCumulant_eq_zero_of_not κ (w ∘ X.orderEmbOfFin rfl) hB).symm

private theorem parts_mapOrderIso_univSubset {α : Type*} [LinearOrder α] (X : Finset α)
    (π : NoncrossingPartition (univ : Finset (Fin #X))) :
    (PaperLib.NoncrossingPartition.mapOrderIso (univSubsetOrderIso X) π).1.parts =
      π.1.parts.image (fun B ↦ B.image (X.orderEmbOfFin rfl)) := by
  rw [PaperLib.NoncrossingPartition.coe_mapOrderIso_apply, PaperLib.Finpartition.parts_mapOrderIso]
  refine image_congr fun B _ ↦ Finset.ext fun x ↦ ?_
  simp only [univSubsetOrderIso, RelIso.coe_fn_mk, mem_image, mem_filter, mem_attach, true_and,
    Subtype.exists, mem_univ, exists_true_left]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩

private theorem sum_prod_ncBlockCumulant_eq {R ι α : Type*} [CommSemiring R] [LinearOrder α]
    (κ : ι → ℕ → R) (w : α → ι) (X : Finset α) :
    (∑ σ : NoncrossingPartition X, ∏ C ∈ σ.1.parts, ncBlockCumulant κ w C) =
      ncFreeMomentSum κ (w ∘ X.orderEmbOfFin rfl) := by
  refine (Fintype.sum_equiv
    (PaperLib.NoncrossingPartition.mapOrderIso (univSubsetOrderIso X)).toEquiv
    _ _ fun π ↦ ?_).symm
  dsimp only [OrderIso.coe_toEquiv]; rw [parts_mapOrderIso_univSubset X π,
    prod_image fun _ _ _ _ h ↦ Finset.image_injective (X.orderEmbOfFin rfl).injective h]
  exact prod_congr rfl fun B _ ↦ (ncBlockCumulant_image_orderEmbOfFin κ w B).symm

private theorem sum_infPartitionEval_ncBlockCumulant_eq {R ι α : Type*} [CommSemiring R]
    [LinearOrder α] (κ κ' : ι → ℕ → R) (w : α → ι) (X : Finset α) :
    (∑ σ : NoncrossingPartition X,
      infPartitionEval (ncBlockCumulant κ w) (ncBlockCumulant κ' w) σ.1) =
      ncInfFreeMomentSum κ κ' (w ∘ X.orderEmbOfFin rfl) := by
  let f : Finset (Fin #X) → Finset α := fun B ↦ B.image (X.orderEmbOfFin rfl)
  have hf : Function.Injective f := Finset.image_injective (X.orderEmbOfFin rfl).injective
  refine (Fintype.sum_equiv
    (PaperLib.NoncrossingPartition.mapOrderIso (univSubsetOrderIso X)).toEquiv
    _ _ fun π ↦ ?_).symm
  dsimp only [OrderIso.coe_toEquiv]; rw [infPartitionEval_def, infPartitionEval_def,
    parts_mapOrderIso_univSubset X π, sum_image fun _ _ _ _ h ↦ hf h]
  refine sum_congr rfl fun V _ ↦ ?_; rw [← ncBlockCumulant_image_orderEmbOfFin κ' w V]
  have he : (π.1.parts.image f).erase (f V) = (π.1.parts.erase V).image f := by
    ext B; simp only [mem_erase, mem_image]
    exact ⟨fun ⟨hne, C, hC, h⟩ ↦ ⟨C, ⟨fun h' ↦ hne (h' ▸ h.symm), hC⟩, h⟩,
      fun ⟨C, ⟨hne, hC⟩, h⟩ ↦ ⟨fun h' ↦ hne (hf (h.trans h')), C, hC, h⟩⟩
  congr 1; rw [he, prod_image fun _ _ _ _ h ↦ hf h]
  exact prod_congr rfl fun B _ ↦ (ncBlockCumulant_image_orderEmbOfFin κ w B).symm

private theorem prod_sort_map_freeAlgebra {R ι α : Type*} [CommSemiring R] [LinearOrder α]
    (w : α → ι) (Y : Finset α) : (Y.sort.map fun k ↦ FreeAlgebra.ι R (w k)).prod =
      (List.ofFn fun u : Fin #Y ↦ FreeAlgebra.ι R ((w ∘ Y.orderEmbOfFin rfl) u)).prod := by
  have hsort : Y.sort = (List.finRange #Y).map (Y.orderEmbOfFin rfl) := by
    refine List.SortedLT.eq_of_mem_iff (sortedLT_sort Y) ?_ fun x ↦ ?_
    · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
      exact (List.sortedLT_finRange #Y).pairwise.imp fun h ↦ (Y.orderEmbOfFin rfl).strictMono h
    · simp only [mem_sort, List.mem_map, List.mem_finRange, true_and]
      exact ⟨fun hx ↦ Set.mem_range.1 ((range_orderEmbOfFin Y rfl).symm ▸ (Finset.mem_coe.2 hx)),
        fun ⟨k, hk⟩ ↦ hk ▸ orderEmbOfFin_mem Y rfl k⟩
  rw [hsort, List.map_map, ← List.ofFn_eq_map]; rfl

private theorem freeCumulant_eq_ncBlockCumulant_of_apply_prod {R ι : Type*} [CommRing R]
    {ψ : FreeAlgebra R ι →ₗ[R] R} (κ : ι → ℕ → R) (hψ : ∀ q, 1 ≤ q → ∀ w : Fin q → ι,
      ψ (List.ofFn (fun u ↦ FreeAlgebra.ι R (w u))).prod = ncFreeMomentSum κ w)
    {n : ℕ} (w : Fin n → ι) {X : Finset (Fin n)} (hX : X.Nonempty) :
    freeCumulant ψ (fun k ↦ FreeAlgebra.ι R (w k)) X = ncBlockCumulant κ w X :=
  freeCumulant_eq_of_forall_apply_prod_eq_sum_prod ψ (fun k ↦ FreeAlgebra.ι R (w k))
    (ncBlockCumulant κ w) (fun Y _ hY ↦ by
      rw [prod_sort_map_freeAlgebra w Y, hψ #Y (card_pos.2 hY), sum_prod_ncBlockCumulant_eq κ w Y])
    hX
end TransportHelpers

section MainCriteria
variable {R T ι : Type*} {A : T → Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
  [∀ t, Semiring (A t)] [∀ t, Algebra R (A t)] {φ : (t : T) → A t →ₗ[R] R}
  {a : (t : T) → ι → A t} {l : Filter T} [l.NeBot]

private theorem list_prod_ofFn_getElem {t : T} (x : ι) (tl : List ι) :
    ((x :: tl).map (a t)).prod =
      (List.ofFn (fun u : Fin (x :: tl).length ↦ a t (x :: tl)[u])).prod := by
  rw [← List.ofFn_getElem_eq_map (x :: tl) (a t)]; rfl

private theorem apply_ofFn_eq_of_tendsto {ψ : FreeAlgebra R ι →ₗ[R] R} {f : ∀ q, (Fin q → ι) → R}
    (hψ : TendstoInMoments φ a l ψ (FreeAlgebra.ι R)) (hf : ∀ q, 1 ≤ q → ∀ w : Fin q → ι,
      Tendsto (fun t ↦ φ t (List.ofFn (fun u ↦ a t (w u))).prod) l (𝓝 (f q w)))
    (q : ℕ) (hq : 1 ≤ q) (w : Fin q → ι) :
    ψ (List.ofFn (fun u ↦ FreeAlgebra.ι R (w u))).prod = f q w := tendsto_nhds_unique
  (by simpa only [List.map_ofFn, Function.comp_def] using (tendstoInMoments_iff.1 hψ) (List.ofFn w))
  (hf q hq w)

/-- **Noncrossing moment–cumulant criterion for asymptotic freeness.** -/
theorem isAsymptoticallyFree_of_tendsto_sum_nc (h1 : ∀ᶠ t in l, φ t 1 = 1) (κ : ι → ℕ → R)
    (hm : ∀ (q : ℕ), 1 ≤ q → ∀ w : Fin q → ι,
      Tendsto (fun t ↦ φ t (List.ofFn (fun u ↦ a t (w u))).prod) l (𝓝 (ncFreeMomentSum κ w))) :
    IsAsymptoticallyFree φ a l ∧ ∃! ψ : FreeAlgebra R ι →ₗ[R] R,
      TendstoInMoments φ a l ψ (FreeAlgebra.ι R) ∧ ψ 1 = 1 ∧
      IsFreelyIndependentElements ψ (FreeAlgebra.ι R) ∧ ∀ (n : ℕ), 1 ≤ n → ∀ w : Fin n → ι,
        freeCumulant ψ (fun k ↦ FreeAlgebra.ι R (w k)) univ = ncBlockCumulant κ w univ := by
  have hlist : ∀ w : List ι, ∃ z : R, Tendsto (fun t ↦ φ t (w.map (a t)).prod) l (𝓝 z) := by
    rintro (_ | ⟨x, tl⟩)
    · exact ⟨1, tendsto_const_nhds.congr' (h1.mono fun _ ht ↦ by simpa using ht.symm)⟩
    · exact ⟨ncFreeMomentSum κ (fun u ↦ (x :: tl)[u]),
        by simpa only [list_prod_ofFn_getElem] using hm (x :: tl).length (by simp) _⟩
  obtain ⟨ψ, hψ, huniq⟩ := existsUnique_tendstoInMoments hlist
  have hψ1 : ψ 1 = 1 := tendsto_nhds_unique
    (by simpa only [List.map_nil, List.prod_nil] using (tendstoInMoments_iff.1 hψ) [])
    (tendsto_const_nhds.congr' (h1.mono fun _ ht ↦ ht.symm))
  have hκ (n : ℕ) (hn : 1 ≤ n) (w : Fin n → ι) : freeCumulant ψ (fun k ↦ FreeAlgebra.ι R (w k))
      univ = ncBlockCumulant κ w univ := freeCumulant_eq_ncBlockCumulant_of_apply_prod κ
    (apply_ofFn_eq_of_tendsto hψ hm) w (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
  have hfree : IsFreelyIndependentElements ψ (FreeAlgebra.ι R) :=
    (isFreelyIndependentElements_iff_freeCumulant_eq_zero hψ1).2 fun n w k k' hkk' ↦ by
      rw [show (FreeAlgebra.ι R ∘ w) = fun k ↦ FreeAlgebra.ι R (w k) from rfl,
        hκ n (by have := k.isLt; omega) w]; exact ncBlockCumulant_univ_eq_zero κ hkk'
  exact ⟨⟨ψ, hψ1, hfree, hψ⟩, ⟨ψ, ⟨hψ, hψ1, hfree, hκ⟩, fun χ hχ ↦ huniq χ hχ.1⟩⟩

/-- **Noncrossing moment–cumulant criterion for asymptotic infinitesimal freeness.** -/
theorem isAsymptoticallyInfinitesimallyFree_of_tendsto_sum_nc {scale : T → R}
    (h1 : ∀ᶠ t in l, φ t 1 = 1) (κ κ' : ι → ℕ → R)
    (hm : ∀ (q : ℕ), 1 ≤ q → ∀ w : Fin q → ι,
      Tendsto (fun t ↦ φ t (List.ofFn (fun u ↦ a t (w u))).prod) l (𝓝 (ncFreeMomentSum κ w)))
    (hm' : ∀ (q : ℕ), 1 ≤ q → ∀ w : Fin q → ι,
      Tendsto (fun t ↦ scale t * (φ t (List.ofFn (fun u ↦ a t (w u))).prod -
        ncFreeMomentSum κ w)) l (𝓝 (ncInfFreeMomentSum κ κ' w))) :
    IsAsymptoticallyInfinitesimallyFree φ a scale l ∧
      ∃! p : (FreeAlgebra R ι →ₗ[R] R) × (FreeAlgebra R ι →ₗ[R] R),
        TendstoInInfinitesimalMoments φ a scale l p.1 p.2 (FreeAlgebra.ι R) ∧
        p.1 1 = 1 ∧ p.2 1 = 0 ∧ IsInfinitesimalFreeElements p.1 p.2 (FreeAlgebra.ι R) ∧
        ∀ (n : ℕ), 1 ≤ n → ∀ w : Fin n → ι,
          freeCumulant p.1 (fun k ↦ FreeAlgebra.ι R (w k)) univ = ncBlockCumulant κ w univ ∧
          infFreeCumulant p.1 p.2 (fun k ↦ FreeAlgebra.ι R (w k)) univ =
            ncBlockCumulant κ' w univ := by
  have hlist : ∀ w : List ι, ∃ z z' : R, Tendsto (fun t ↦ φ t (w.map (a t)).prod) l (𝓝 z) ∧
      Tendsto (fun t ↦ scale t * (φ t (w.map (a t)).prod - z)) l (𝓝 z') := by
    rintro (_ | ⟨x, tl⟩)
    · exact ⟨1, 0, tendsto_const_nhds.congr' (h1.mono fun _ ht ↦ by simpa using ht.symm),
        tendsto_const_nhds.congr' (h1.mono fun _ ht ↦ by simp [ht])⟩
    · exact ⟨ncFreeMomentSum κ (fun u ↦ (x :: tl)[u]), ncInfFreeMomentSum κ κ'
        (fun u ↦ (x :: tl)[u]), by simpa only [list_prod_ofFn_getElem] using hm _ (by simp) _,
        by simpa only [list_prod_ofFn_getElem] using hm' _ (by simp) _⟩
  obtain ⟨⟨ψ, ψ'⟩, ⟨htend, hψ1, hψ'1⟩, huniq⟩ :=
    existsUnique_tendstoInInfinitesimalMoments_normalized h1 hlist
  have hψp := apply_ofFn_eq_of_tendsto htend.1 hm
  have hψ'p (q : ℕ) (hq : 1 ≤ q) (w : Fin q → ι) : ψ' (List.ofFn (fun u ↦
      FreeAlgebra.ι R (w u))).prod = ncInfFreeMomentSum κ κ' w := tendsto_nhds_unique (by
    simpa only [List.map_ofFn, Function.comp_def, hψp q hq w] using htend.2 (List.ofFn w))
    (hm' q hq w)
  have hκ_all (n : ℕ) (hn : 1 ≤ n) (w : Fin n → ι) : freeCumulant ψ (fun k ↦ FreeAlgebra.ι R (w k))
      univ = ncBlockCumulant κ w univ ∧ infFreeCumulant ψ ψ' (fun k ↦ FreeAlgebra.ι R (w k)) univ =
      ncBlockCumulant κ' w univ := by
    have hu : (univ : Finset (Fin n)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩
    refine ⟨freeCumulant_eq_ncBlockCumulant_of_apply_prod κ hψp w hu,
      infFreeCumulant_eq_of_forall_apply'_prod_eq_sum ψ ψ' (fun k ↦ FreeAlgebra.ι R (w k))
        (ncBlockCumulant κ' w) (fun Y _ hY ↦ ?_) hu⟩
    rw [prod_sort_map_freeAlgebra w Y, hψ'p #Y (card_pos.2 hY),
      ← sum_infPartitionEval_ncBlockCumulant_eq κ κ' w Y]
    refine sum_congr rfl fun π _ ↦ ?_; rw [infPartitionEval_def, infPartitionEval_def]
    exact sum_congr rfl fun V _ ↦ congrArg _ (prod_congr rfl fun B hB ↦
      (freeCumulant_eq_ncBlockCumulant_of_apply_prod κ hψp w
        (π.1.nonempty_of_mem_parts (mem_of_mem_erase hB))).symm)
  have hfree : IsInfinitesimalFreeElements ψ ψ' (FreeAlgebra.ι R) :=
    (isInfinitesimalFreeElements_iff_freeCumulant_eq_zero hψ1 hψ'1).2 fun n w k k' hkk' ↦
      ⟨(hκ_all n (by have := k.isLt; omega) w).1.trans (ncBlockCumulant_univ_eq_zero κ hkk'),
        (hκ_all n (by have := k.isLt; omega) w).2.trans (ncBlockCumulant_univ_eq_zero κ' hkk')⟩
  exact ⟨⟨ψ, ψ', hψ1, hψ'1, hfree, htend⟩, ⟨(ψ, ψ'), ⟨htend, hψ1, hψ'1, hfree, hκ_all⟩,
    fun q hq ↦ huniq q ⟨hq.1, hq.2.1, hq.2.2.1⟩⟩⟩
end MainCriteria
end NoncrossingCriteria
/-! ### Non-vacuity and separation witnesses -/
section Witnesses
open DualNumber
private theorem isInfinitesimalFree_dualNumber_top :
    let φ₀ : DualNumber ℚ →ₗ[ℚ] ℚ := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap
    let φ₀' : DualNumber ℚ →ₗ[ℚ] ℚ := TrivSqZeroExt.sndHom ℚ ℚ
    IsInfinitesimalFree φ₀ φ₀' (fun _ : Fin 2 ↦ ⊤) := by
  intro φ₀ φ₀'
  have hvan : ∀ l : List (Fin 2 × DualNumber ℚ), l ≠ [] → (∀ y ∈ l, φ₀ y.2 = 0) →
      (2 ≤ l.length → (l.map Prod.snd).prod = 0) ∧ φ₀ (l.map Prod.snd).prod = 0 := by
    rintro (_ | ⟨x, _ | ⟨y, tl⟩⟩) hne hc
    · exact ⟨by simp, (hne rfl).elim⟩
    · exact ⟨by simp, by simpa using hc x (by simp)⟩
    · have hx : x.2.fst = 0 := hc x (by simp); have hy : y.2.fst = 0 := hc y (by simp)
      have hm : ((x :: y :: tl).map Prod.snd).prod = 0 := by
        have hxy : x.2 * y.2 = 0 := by ext <;> simp [hx, hy]
        rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc, hxy,
          zero_mul]
      exact ⟨fun _ ↦ hm, by rw [hm, map_zero]⟩
  refine isInfinitesimalFree_iff.mpr
    ⟨isFreelyIndependent_iff.mpr fun w hne _ _ hc ↦ (hvan w hne hc).2, ?_⟩
  rintro (_ | ⟨x, _ | ⟨y, tl⟩⟩) hne _ _ hc
  · exact (hne rfl).elim
  · simp [φ₀]
  · rw [(hvan _ hne hc).1 (by simp), map_zero]; symm; refine sum_eq_zero fun k _ ↦ ?_
    have hne' : (x :: y :: tl).take k ++ (x :: y :: tl).drop (k + 1) ≠ [] := fun hemp ↦ by
      have := congrArg List.length hemp; have hk := k.isLt
      simp only [List.length_append, List.length_take, List.length_drop, List.length_nil,
        List.length_cons] at this hk; omega
    rw [(hvan _ hne' fun z hz ↦ (List.mem_append.1 hz).elim
      (fun h ↦ hc z (List.mem_of_mem_take h)) (fun h ↦ hc z (List.mem_of_mem_drop h))).2, mul_zero]

/-- Positive non-vacuity witness on `DualNumber ℚ` over `ℚ` with `scale n = n` and `ψ' ≠ 0`. -/
theorem exists_isAsymptoticallyInfinitesimallyFree_dualNumber :
    ∃ (φ : ℕ → DualNumber ℚ →ₗ[ℚ] ℚ) (a : ℕ → Fin 2 → DualNumber ℚ) (scale : ℕ → ℚ)
      (ψ ψ' : FreeAlgebra ℚ (Fin 2) →ₗ[ℚ] ℚ), (∀ n, φ n 1 = 1) ∧
      IsAsymptoticallyInfinitesimallyFree φ a scale atTop ∧
      TendstoInInfinitesimalMoments φ a scale atTop ψ ψ' (FreeAlgebra.ι ℚ) ∧
      ψ (FreeAlgebra.ι ℚ 0) = 1 ∧ ψ' (FreeAlgebra.ι ℚ 0) = 1 ∧
      ψ' (FreeAlgebra.ι ℚ 1) = 3 ∧ ψ' ≠ 0 := by
  let φ₀ : DualNumber ℚ →ₗ[ℚ] ℚ := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap
  let φ₀' : DualNumber ℚ →ₗ[ℚ] ℚ := TrivSqZeroExt.sndHom ℚ ℚ
  let b : Fin 2 → DualNumber ℚ :=
    ![1 + (ε : DualNumber ℚ), (2 : ℚ) • 1 + (3 : ℚ) • (ε : DualNumber ℚ)]
  have hprod : ∀ᶠ n : ℕ in atTop, (n : ℚ) * (n : ℚ)⁻¹ = 1 :=
    (eventually_ne_atTop 0).mono fun _ hn ↦ mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn)
  have htend_b := tendstoInInfinitesimalMoments_add_smul tendsto_inv_atTop_nhds_zero_nat hprod
    φ₀ φ₀' b
  have h0_ψ' : jointDistribution φ₀' b (FreeAlgebra.ι ℚ 0) = 1 := by simp [φ₀', b]
  refine ⟨fun n : ℕ ↦ φ₀ + (n : ℚ)⁻¹ • φ₀', fun _ ↦ b, fun n : ℕ ↦ (n : ℚ),
    jointDistribution φ₀ b, jointDistribution φ₀' b, fun n ↦ by simp [φ₀, φ₀'],
    isAsymptoticallyInfinitesimallyFree_of_tendstoInInfinitesimalMoments rfl rfl
      (isInfinitesimalFreeElements_iff.mpr (isInfinitesimalFree_dualNumber_top.mono fun _ ↦ le_top))
      htend_b, htend_b.congr_limit (jointDistribution_ι _).symm (jointDistribution_ι _).symm,
    by simp [φ₀, b], h0_ψ', by simp [φ₀', b], fun hz ↦ ?_⟩
  have hc := LinearMap.congr_fun hz (FreeAlgebra.ι ℚ 0)
  rw [h0_ψ', LinearMap.zero_apply] at hc; norm_num at hc

/-- Separation witness on `Polynomial ℚ` over `ℚ`: `IsAsymptoticallyFree` with convergent
infinitesimal moments at scale `n`, yet failing `IsAsymptoticallyInfinitesimallyFree`. -/
theorem exists_isAsymptoticallyFree_and_not_isAsymptoticallyInfinitesimallyFree :
    ∃ (φ : ℕ → Polynomial ℚ →ₗ[ℚ] ℚ) (a : ℕ → Fin 2 → Polynomial ℚ) (scale : ℕ → ℚ),
      (∀ n, φ n 1 = 1) ∧ IsAsymptoticallyFree φ a atTop ∧
      (∃ ψ ψ' : FreeAlgebra ℚ (Fin 2) →ₗ[ℚ] ℚ, ψ 1 = 1 ∧ ψ' 1 = 0 ∧
        TendstoInInfinitesimalMoments φ a scale atTop ψ ψ' (FreeAlgebra.ι ℚ)) ∧
      ¬ IsAsymptoticallyInfinitesimallyFree φ a scale atTop := by
  let φ₀ : Polynomial ℚ →ₗ[ℚ] ℚ := Polynomial.lcoeff ℚ 0
  let φ₀' : Polynomial ℚ →ₗ[ℚ] ℚ := Polynomial.lcoeff ℚ 2
  let b : Fin 2 → Polynomial ℚ := fun _ ↦ Polynomial.X
  have hφ0 : φ₀ 1 = 1 := by simp [φ₀]
  have hφ0' : φ₀' 1 = 0 := by simp [φ₀', Polynomial.coeff_one]
  have hfree0 : IsFreelyIndependentElements φ₀ b := by
    rw [isFreelyIndependentElements_iff]
    refine IsFreelyIndependent.mono (isFreelyIndependent_iff.mpr ?_) fun _ ↦ le_top
    intro w hne _ _ hc; rcases List.exists_cons_of_ne_nil hne with ⟨x, tl, rfl⟩
    have hx0 : x.2.coeff 0 = 0 := hc x (by simp); change (x.2 * (tl.map Prod.snd).prod).coeff 0 = 0
    rw [Polynomial.mul_coeff_zero, hx0, zero_mul]
  have hprod : ∀ᶠ n : ℕ in atTop, (n : ℚ) * (n : ℚ)⁻¹ = 1 :=
    (eventually_ne_atTop 0).mono fun _ hn ↦ mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn)
  have htend_b := tendstoInInfinitesimalMoments_add_smul tendsto_inv_atTop_nhds_zero_nat hprod
    φ₀ φ₀' b
  have htend0 : TendstoInInfinitesimalMoments (fun n : ℕ ↦ φ₀ + (n : ℚ)⁻¹ • φ₀') (fun _ ↦ b)
      (fun n : ℕ ↦ (n : ℚ)) atTop (jointDistribution φ₀ b) (jointDistribution φ₀' b)
      (FreeAlgebra.ι ℚ) :=
    htend_b.congr_limit (jointDistribution_ι _).symm (jointDistribution_ι _).symm
  refine ⟨fun n : ℕ ↦ φ₀ + (n : ℚ)⁻¹ • φ₀', fun _ ↦ b, fun n : ℕ ↦ (n : ℚ),
    fun n ↦ by simp [hφ0, hφ0'], isAsymptoticallyFree_of_tendstoInMoments hφ0 hfree0 htend_b.1,
    ⟨jointDistribution φ₀ b, jointDistribution φ₀' b, by simp [hφ0], by simp [hφ0'], htend0⟩, ?_⟩
  rintro ⟨ψ, ψ', -, -, hfree, htend⟩
  have h1 : ψ = jointDistribution φ₀ b := by
    simpa only [jointDistribution_ι] using htend.jointDistribution_eq htend0
  have h2 : ψ' = jointDistribution φ₀' b := by
    simpa only [jointDistribution_ι] using htend.infJointDistribution_eq htend0
  rw [h1, h2, isInfinitesimalFreeElements_jointDistribution_iff] at hfree
  have hmul := hfree.apply'_mul_of_ne hφ0 hφ0' (i := 0) (j := 1) (by decide)
  simp [φ₀, φ₀', b, ← sq] at hmul
end Witnesses

end PaperLib.ProbabilityTheory
