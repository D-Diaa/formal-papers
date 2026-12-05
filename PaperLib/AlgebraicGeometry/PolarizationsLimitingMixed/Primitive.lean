module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.GradedWeilForm
public import TauCeti.LinearAlgebra.End.JordanChain.Partition

/-!
# Primitive Subspaces, Lefschetz Decompositions, and Graded Weil Nondegeneracy

For `N : Module.End R V` and `W` satisfying `LinearMap.IsMonodromyWeightFiltration` centered at
`w : ℤ`, the kernels of `Gr^W_{w + r}(N ^ (r + 1))` define the primitive graded submodules
`P_{w + r}(N, W)` and yield the algebraic Lefschetz primitive decomposition of `Gr^W_k V`,
Jordan-partition dimension formulas, and primitive `gradedWeilForm` nondegeneracy.

## Main declarations
* `Module.End.JordanChainBasis.monodromyWeightGradedBasis`, `primitiveGradedPosBasis`,
  `Module.End.primitiveGradedPos`, `Module.End.primitiveGraded`, `Module.End.lefschetzSummand`,
  `Module.End.lefschetzSummandPos`
* `LinearMap.IsMonodromyWeightFiltration.injective_weightFiltrationGradedMap`,
  `LinearMap.IsMonodromyWeightFiltration.primitiveGradedPosMapEquiv`,
  `LinearMap.IsMonodromyWeightFiltration.isCompl_primitiveGradedPos_range`,
  `LinearMap.IsMonodromyWeightFiltration.isInternal_lefschetzSummand`,
  `LinearMap.IsMonodromyWeightFiltration.isInternal_lefschetzSummandPos`,
  `LinearMap.IsMonodromyWeightFiltration.isInternal_lefschetzSummand_sub_nat`
* `Module.End.finrank_primitiveGradedPos_eq_count_jordanPartition`,
  `Module.End.natCast_finrank_primitiveGradedPos_eq`,
  `Module.End.finrank_primitiveGradedPos_eq_ker_sub`,
  `Module.End.finrank_weightFiltrationGraded_add_nat_eq_finsum`
* `LinearMap.BilinForm.gradedWeilForm_eq_zero_of_mem_lefschetzSummandPos`,
  `LinearMap.BilinForm.lefschetzSummandPos_le_orthogonal_gradedWeilForm`,
  `LinearMap.BilinForm.nondegenerate_restrict_primitiveGradedPos`,
  `LinearMap.BilinForm.nondegenerate_restrict_primitiveGradedPos_monodromy`,
  `LinearMap.BilinForm.nondegenerate_restrict_primitiveGradedPos_monodromy_of_symm_weight`
-/
public section
open scoped DirectSum
namespace Module.End
section Helpers
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
private def weightFiltrationGradedCongr (W : ℤ → Submodule R V) {k l : ℤ} (h : k = l) :
    LinearMap.filtrationGraded W k ≃ₗ[R] LinearMap.filtrationGraded W l :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq (W k) (W l) (congrArg W h)) <| by
    subst h; ext x; simp

private lemma weightFiltrationGradedCongr_mk (W : ℤ → Submodule R V) {k l : ℤ} (h : k = l)
    (x : W k) : weightFiltrationGradedCongr W h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x.1, h ▸ x.2⟩ := rfl

private lemma subsingleton_weightFiltrationGraded_of_eq_top {W : ℤ → Submodule R V}
    (hmono : Monotone W) {k₁ l : ℤ} (hk₁ : W k₁ = ⊤) (hl : k₁ < l) :
    Subsingleton (LinearMap.filtrationGraded W l) := by
  have hl1 : W (l - 1) = ⊤ := top_unique (hk₁ ▸ hmono (by omega))
  refine ⟨fun u v ↦ ?_⟩; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [Submodule.Quotient.eq, Submodule.submoduleOf, Submodule.mem_comap, hl1]
  exact Submodule.mem_top

private lemma isCompl_ker_range_of_bijective_comp {A B C : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {φ : A →ₗ[R] B} {ψ : B →ₗ[R] C} (hbij : Function.Bijective (ψ ∘ₗ φ)) :
    IsCompl (LinearMap.ker ψ) (LinearMap.range φ) := by
  refine ⟨disjoint_iff_inf_le.2 ?_, codisjoint_iff.2 (top_unique fun x _ ↦ ?_)⟩
  · rintro u ⟨hu_ker, z, rfl⟩
    have hz : (ψ ∘ₗ φ) z = (ψ ∘ₗ φ) 0 := by simp [LinearMap.mem_ker.1 hu_ker]
    rw [hbij.1 hz, map_zero]; exact zero_mem _
  · obtain ⟨z, hz⟩ := hbij.2 (ψ x)
    have hmem_ker : x - φ z ∈ LinearMap.ker ψ := by simp [← LinearMap.comp_apply, hz]
    simpa only [sub_add_cancel] using add_mem (Submodule.mem_sup_left hmem_ker)
      (Submodule.mem_sup_right (LinearMap.mem_range_self φ z))

private lemma iSupIndep_map_of_injective {ι A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {M : ι → Submodule R A} (hM : iSupIndep M)
    {φ : A →ₗ[R] B} (hφ : Function.Injective φ) : iSupIndep (fun i ↦ (M i).map φ) := by
  rw [iSupIndep_def] at hM ⊢; refine fun i ↦ disjoint_iff_inf_le.2 ?_
  rintro y ⟨⟨a, ha, rfl⟩, hy⟩
  have hsup : (⨆ j, ⨆ (_ : j ≠ i), (M j).map φ) = (⨆ j, ⨆ (_ : j ≠ i), M j).map φ := by
    simp only [Submodule.map_iSup]
  obtain ⟨b, hb, hba⟩ := hsup ▸ hy; have hab : a = b := hφ hba.symm; subst hab
  rw [(Submodule.mem_bot R).1 (disjoint_iff_inf_le.1 (hM i) ⟨ha, hb⟩), map_zero]; exact zero_mem _

private lemma isInternal_nat_of_succ {T : Type*} [AddCommGroup T] [Module R T]
    {B : ℕ → Submodule R T} (hind : iSupIndep (fun m ↦ B (m + 1)))
    (hcompl : IsCompl (B 0) (⨆ m, B (m + 1))) : DirectSum.IsInternal B := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hsup_eq : (⨆ j, B j) = B 0 ⊔ ⨆ m, B (m + 1) := le_antisymm
    (iSup_le fun j ↦ match j with
      | 0 => le_sup_left | m + 1 => le_trans (le_iSup (fun n ↦ B (n + 1)) m) le_sup_right)
    (sup_le (le_iSup B 0) (iSup_le fun m ↦ le_iSup B (m + 1)))
  refine ⟨iSupIndep_def.2 fun j ↦ ?_, hsup_eq.trans hcompl.sup_eq_top⟩
  rcases j with _ | m
  · exact hcompl.disjoint.mono_right (iSup_le fun k ↦ iSup_le fun hk ↦ match k with
      | 0 => absurd rfl hk | n + 1 => le_iSup (fun t ↦ B (t + 1)) n)
  · rw [disjoint_iff_inf_le]; rintro x ⟨hx_m, hx_other⟩
    have hle : (⨆ k, ⨆ (_ : k ≠ m + 1), B k) ≤ B 0 ⊔ ⨆ n, ⨆ (_ : n ≠ m), B (n + 1) :=
      iSup_le fun k ↦ iSup_le fun hk ↦ match k with
        | 0 => le_sup_left | n + 1 => le_trans (le_iSup₂_of_le n (by omega) le_rfl) le_sup_right
    obtain ⟨b₀, hb₀, y, hy, rfl⟩ := Submodule.mem_sup.1 (hle hx_other)
    have hy_all : y ∈ ⨆ n, B (n + 1) :=
      (iSup_le fun n ↦ iSup_le fun _ ↦ le_iSup (fun t ↦ B (t + 1)) n) hy
    have hb₀_mem : b₀ ∈ B 0 ⊓ ⨆ n, B (n + 1) := ⟨hb₀, by
      rw [show b₀ = (b₀ + y) - y by abel]
      exact sub_mem (le_iSup (fun n ↦ B (n + 1)) m hx_m) hy_all⟩
    rw [(Submodule.mem_bot R).1 (disjoint_iff_inf_le.1 hcompl.disjoint hb₀_mem), zero_add] at hx_m ⊢
    exact disjoint_iff_inf_le.1 (iSupIndep_def.1 hind m) ⟨hx_m, hy⟩

private lemma isInternal_map_equiv {ι A B : Type*} [DecidableEq ι]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {M : ι → Submodule R A} (hM : DirectSum.IsInternal M) (e : A ≃ₗ[R] B) :
    DirectSum.IsInternal (fun i ↦ (M i).map e.toLinearMap) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hM ⊢
  refine ⟨iSupIndep_map_of_injective hM.1 e.injective, ?_⟩
  rw [← Submodule.map_iSup, hM.2, Submodule.map_top, LinearMap.range_eq_top]; exact e.surjective

private lemma isInternal_reindex {ι κ A : Type*} [DecidableEq ι] [DecidableEq κ]
    [AddCommGroup A] [Module R A] {M : ι → Submodule R A} {N' : κ → Submodule R A}
    (σ : κ ≃ ι) (hMN : ∀ k, N' k = M (σ k)) (hM : DirectSum.IsInternal M) :
    DirectSum.IsInternal N' := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hM ⊢
  have hfun : N' = fun k ↦ M (σ k) := funext hMN; subst hfun
  have hsup_eq : (⨆ k, M (σ k)) = ⨆ i, M i := le_antisymm (iSup_le fun k ↦ le_iSup M (σ k))
    (iSup_le fun i ↦ σ.apply_symm_apply i ▸ le_iSup (fun k ↦ M (σ k)) (σ.symm i))
  refine ⟨iSupIndep_def.2 fun k ↦ (iSupIndep_def.1 hM.1 (σ k)).mono_right ?_, hsup_eq.trans hM.2⟩
  exact iSup_le fun k' ↦ iSup_le fun hk' ↦ le_trans
    (le_iSup (fun _ : σ k' ≠ σ k ↦ M (σ k')) (σ.injective.ne hk'))
    (le_iSup (fun i' ↦ ⨆ (_ : i' ≠ σ k), M i') (σ k'))
end Helpers
/-! ### 1. Graded Jordan-chain basis -/
namespace JordanChainBasis
section Ring
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {N : End R V} {ι : Type*}
/-- Every Jordan-chain basis vector `c.basis p` of weight at most `k` lies in `M_k(N, w)`. -/
theorem basis_mem_monodromyWeightFiltration (c : N.JordanChainBasis ι) {w k : ℤ}
    {p : Σ α : ι, Fin (c.len α)} (hp : w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) ≤ k) :
    c.basis p ∈ N.monodromyWeightFiltration w k :=
  (c.monodromyWeightFiltration_eq_span w k).symm ▸ Submodule.subset_span ⟨p, hp, rfl⟩

private noncomputable def gradedBasisVec (c : N.JordanChainBasis ι) (w k : ℤ)
    (q : {p : Σ α : ι, Fin (c.len α) // w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = k}) :
    LinearMap.filtrationGraded (N.monodromyWeightFiltration w) k :=
  Submodule.Quotient.mk ⟨c.basis q.1, c.basis_mem_monodromyWeightFiltration q.2.le⟩

private lemma linearIndependent_gradedBasisVec (c : N.JordanChainBasis ι) (w k : ℤ) :
    LinearIndependent R (c.gradedBasisVec w k) := by
  rw [linearIndependent_iff]; intro l hl; ext q; rw [Finsupp.zero_apply]
  let π := Submodule.mkQ ((N.monodromyWeightFiltration w (k - 1)).submoduleOf
    (N.monodromyWeightFiltration w k))
  have hmk : Finsupp.linearCombination R (c.gradedBasisVec w k) l =
      π ⟨l.sum fun r a ↦ a • c.basis r.1, Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (c.basis_mem_monodromyWeightFiltration r.2.le)⟩ := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hsum : (∑ r ∈ l.support, l r • c.gradedBasisVec w k r) =
        ∑ r ∈ l.support, π (l r • ⟨c.basis r.1, c.basis_mem_monodromyWeightFiltration r.2.le⟩) :=
      Finset.sum_congr rfl fun r _ ↦ (map_smul π (l r) _).symm
    rw [hsum, ← map_sum]; congr 1; apply Subtype.ext; simp [Finsupp.sum]
  rw [hmk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hl
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply] at hl
  have hcoord := (c.mem_monodromyWeightFiltration_iff.1 hl) q.1 (by have := q.2; omega)
  have hrepr : c.basis.repr (l.sum fun r a ↦ a • c.basis r.1) q.1 = l q := by
    classical
    change c.basis.coord q.1 (l.sum fun r a ↦ a • c.basis r.1) = l q
    rw [Finsupp.sum, map_sum]
    simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul]
    by_cases hq : q ∈ l.support
    · rw [Finset.sum_eq_single q (fun r _ hrq ↦ by
        rw [Finsupp.single_eq_of_ne (Subtype.val_injective.ne hrq).symm, mul_zero])
        (fun hnot ↦ absurd hq hnot)]; simp
    · rw [Finset.sum_eq_zero (fun r hr ↦ by
        rw [Finsupp.single_eq_of_ne (Subtype.val_injective.ne (ne_of_mem_of_not_mem hr hq)).symm,
          mul_zero]), Finsupp.notMem_support_iff.1 hq]
  exact hrepr.symm.trans hcoord

private lemma top_le_span_gradedBasisVec (c : N.JordanChainBasis ι) (w k : ℤ) :
    (⊤ : Submodule R (LinearMap.filtrationGraded (N.monodromyWeightFiltration w) k)) ≤
      Submodule.span R (Set.range (c.gradedBasisVec w k)) := by
  intro u _; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  let S : Submodule R (N.monodromyWeightFiltration w k) :=
    (Submodule.span R (Set.range (c.gradedBasisVec w k))).comap
      (Submodule.mkQ ((N.monodromyWeightFiltration w (k - 1)).submoduleOf
        (N.monodromyWeightFiltration w k)))
  have hle : N.monodromyWeightFiltration w k ≤
      S.map (N.monodromyWeightFiltration w k).subtype := by
    refine (c.monodromyWeightFiltration_eq_span w k).le.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨p, hp, rfl⟩
    by_cases heq : w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = k
    · exact ⟨⟨c.basis p, c.basis_mem_monodromyWeightFiltration hp⟩,
        Submodule.subset_span ⟨⟨p, heq⟩, rfl⟩, rfl⟩
    · refine ⟨⟨c.basis p, c.basis_mem_monodromyWeightFiltration hp⟩, ?_, rfl⟩
      have h0 : (Submodule.Quotient.mk ⟨c.basis p, c.basis_mem_monodromyWeightFiltration hp⟩ :
          LinearMap.filtrationGraded (N.monodromyWeightFiltration w) k) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (c.basis_mem_monodromyWeightFiltration (by omega))
      change Submodule.Quotient.mk _ ∈ Submodule.span R _; rw [h0]; exact zero_mem _
  obtain ⟨z, hz, hzy⟩ := hle y.2; exact Subtype.ext hzy ▸ hz

/-- The `R`-basis of `Gr^{M(N, w)}_k V` formed by the cosets of Jordan-chain basis vectors
`c.basis p` of exact weight `w + c.len p.1 - 1 - 2 * p.2 = k`. -/
noncomputable def monodromyWeightGradedBasis (c : N.JordanChainBasis ι) (w k : ℤ) :
    Module.Basis {p : Σ α : ι, Fin (c.len α) // w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = k}
      R (LinearMap.filtrationGraded (N.monodromyWeightFiltration w) k) :=
  Module.Basis.mk (c.linearIndependent_gradedBasisVec w k) (c.top_le_span_gradedBasisVec w k)

/-- Evaluation of `monodromyWeightGradedBasis` on `q` yields the coset of `c.basis q.1`. -/
@[simp] theorem monodromyWeightGradedBasis_apply (c : N.JordanChainBasis ι) (w k : ℤ)
    (q : {p : Σ α : ι, Fin (c.len α) // w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = k}) :
    c.monodromyWeightGradedBasis w k q =
      Submodule.Quotient.mk ⟨c.basis q.1, c.basis_mem_monodromyWeightFiltration q.2.le⟩ := by
  rw [monodromyWeightGradedBasis, Module.Basis.mk_apply, gradedBasisVec]

/-- Bijection `(α, b) ↦ (α, b + r)` between Jordan-chain indices of weights `w + r` and `w - r`. -/
def lefschetzShiftIndexEquiv (c : N.JordanChainBasis ι) (w : ℤ) (r : ℕ) :
    {p : Σ α : ι, Fin (c.len α) // w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = w + r} ≃
      {p : Σ α : ι, Fin (c.len α) // w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = w - r} where
  toFun q := ⟨⟨q.1.1, ⟨(q.1.2 : ℕ) + r, by have := q.2; omega⟩⟩,
    by have := q.2; dsimp only; push_cast; omega⟩
  invFun q := ⟨⟨q.1.1, ⟨(q.1.2 : ℕ) - r, by have := q.2; omega⟩⟩,
    by have := q.2; dsimp only; omega⟩
  left_inv := fun ⟨⟨_, ⟨b, _⟩⟩, _⟩ ↦
    Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext (show b + r - r = b by omega))))
  right_inv := fun ⟨⟨α, ⟨b, _⟩⟩, hwt⟩ ↦
    Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext
      (show b - r + r = b by dsimp only at hwt; omega))))

/-- The Lefschetz index shift preserves the Jordan-chain index `α`. -/
@[simp] theorem fst_lefschetzShiftIndexEquiv_apply (c : N.JordanChainBasis ι) (w : ℤ) (r : ℕ)
    (q : {p : Σ α : ι, Fin (c.len α) // w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = w + r}) :
    (c.lefschetzShiftIndexEquiv w r q).1.1 = q.1.1 := by rw [lefschetzShiftIndexEquiv]; rfl

/-- The Lefschetz index shift advances the position along the Jordan chain by `r`. -/
@[simp] theorem val_snd_lefschetzShiftIndexEquiv_apply (c : N.JordanChainBasis ι) (w : ℤ) (r : ℕ)
    (q : {p : Σ α : ι, Fin (c.len α) // w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = w + r}) :
    ((c.lefschetzShiftIndexEquiv w r q).1.2 : ℕ) = (q.1.2 : ℕ) + r := by
  rw [lefschetzShiftIndexEquiv]; rfl

/-- The inverse Lefschetz index shift preserves the Jordan-chain index `α`. -/
@[simp] theorem fst_lefschetzShiftIndexEquiv_symm_apply (c : N.JordanChainBasis ι) (w : ℤ) (r : ℕ)
    (q : {p : Σ α : ι, Fin (c.len α) // w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = w - r}) :
    ((c.lefschetzShiftIndexEquiv w r).symm q).1.1 = q.1.1 := by rw [lefschetzShiftIndexEquiv]; rfl

/-- The inverse Lefschetz index shift decreases the position along the Jordan chain by `r`. -/
@[simp] theorem val_snd_lefschetzShiftIndexEquiv_symm_apply (c : N.JordanChainBasis ι) (w : ℤ)
    (r : ℕ)
    (q : {p : Σ α : ι, Fin (c.len α) // w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = w - r}) :
    (((c.lefschetzShiftIndexEquiv w r).symm q).1.2 : ℕ) = (q.1.2 : ℕ) - r := by
  rw [lefschetzShiftIndexEquiv]; rfl

/-- `Gr^{M(N, w)}_{w + r}(N ^ r)` maps `monodromyWeightGradedBasis` cosets to `r`-shifted cosets. -/
theorem lefschetzGradedEquiv_monodromyWeightGradedBasis (c : N.JordanChainBasis ι)
    (w : ℤ) (r : ℕ)
    (q : {p : Σ α : ι, Fin (c.len α) // w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = w + r}) :
    c.lefschetzGradedEquiv w r (c.monodromyWeightGradedBasis w (w + r) q) =
      c.monodromyWeightGradedBasis w (w - r) (c.lefschetzShiftIndexEquiv w r q) := by
  rcases q with ⟨⟨α, ⟨b, hb⟩⟩, hwt⟩
  rw [lefschetzGradedEquiv_apply, monodromyWeightGradedBasis_apply, lefschetzGradedMap_mk,
    monodromyWeightGradedBasis_apply]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change (N ^ r) (c.basis ⟨α, ⟨b, hb⟩⟩) = c.basis ⟨α, ⟨b + r, _⟩⟩
  have hlt : b + r < c.len α := by dsimp only at hwt; omega
  rw [c.pow_apply_basis r α ⟨b, hb⟩, dite_eq_left_of_eq_true (eq_true hlt)]
end Ring
end JordanChainBasis
/-! ### 2. Primitive graded submodules -/
section PrimitiveDefs
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
/-- The primitive graded submodule `P_{w + r}(N, W) = ker(Gr^W_{w + r}(N ^ (r + 1)))` inside
`Gr^W_{w + r} V` for `r : ℕ`. -/
def primitiveGradedPos (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (w : ℤ) (r : ℕ) :
    Submodule R (LinearMap.filtrationGraded W (w + r)) :=
  LinearMap.ker (weightFiltrationGradedMap N W (r + 1) (w + r) (w - r - 2)
    (map_pow_le_of_map_sub_two_le hN (r + 1) (by push_cast; omega))
    (map_pow_le_of_map_sub_two_le hN (r + 1) (by push_cast; omega)))

/-- Definitional unfolding of `primitiveGradedPos` as the kernel of `Gr^W_{w + r}(N ^ (r + 1))`. -/
theorem primitiveGradedPos_def (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (w : ℤ) (r : ℕ) :
    N.primitiveGradedPos W hN w r = LinearMap.ker (weightFiltrationGradedMap N W (r + 1) (w + r)
      (w - r - 2) (map_pow_le_of_map_sub_two_le hN (r + 1) (by push_cast; omega))
      (map_pow_le_of_map_sub_two_le hN (r + 1) (by push_cast; omega))) := by rw [primitiveGradedPos]

/-- The primitive graded submodule `P_k(N, W) ⊆ Gr^W_k V` for general `k : ℤ`, equal to `⊥` for
`k < w` and `ker(Gr^W_k(N ^ ((k - w).toNat + 1)))` for `w ≤ k`. -/
def primitiveGraded (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (w k : ℤ) :
    Submodule R (LinearMap.filtrationGraded W k) :=
  if k < w then ⊥ else LinearMap.ker (weightFiltrationGradedPow N W hN ((k - w).toNat + 1) k)

/-- Definitional unfolding of `primitiveGraded`. -/
theorem primitiveGraded_def (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (w k : ℤ) : N.primitiveGraded W hN w k = if k < w then ⊥
      else LinearMap.ker (weightFiltrationGradedPow N W hN ((k - w).toNat + 1) k) := by
  rw [primitiveGraded]
section PrimitiveLemmas
variable {N : End R V} {W : ℤ → Submodule R V} {hN : ∀ k, (W k).map N ≤ W (k - 2)} {w : ℤ}
/-- Membership in `primitiveGradedPos` characterizes the kernel of `Gr^W_{w + r}(N ^ (r + 1))`. -/
@[simp, grind =] theorem mem_primitiveGradedPos_iff {r : ℕ}
    {u : LinearMap.filtrationGraded W (w + r)} :
    u ∈ N.primitiveGradedPos W hN w r ↔ weightFiltrationGradedMap N W (r + 1) (w + r) (w - r - 2)
      (map_pow_le_of_map_sub_two_le hN (r + 1) (by push_cast; omega))
      (map_pow_le_of_map_sub_two_le hN (r + 1) (by push_cast; omega)) u = 0 := by
  rw [primitiveGradedPos_def, LinearMap.mem_ker]

/-- `Submodule.Quotient.mk x` lies in `primitiveGradedPos` iff `(N ^ (r + 1)) x ∈ W (w - r - 3)`. -/
theorem mk_mem_primitiveGradedPos_iff {r : ℕ} {x : W (w + r)} :
    Submodule.Quotient.mk x ∈ N.primitiveGradedPos W hN w r ↔
      (N ^ (r + 1)) (x : V) ∈ W (w - r - 3) := by
  rw [mem_primitiveGradedPos_iff, weightFiltrationGradedMap_mk, Submodule.Quotient.mk_eq_zero,
    Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply]
  exact eq_iff_iff.1 (congrArg ((N ^ (r + 1)) (x : V) ∈ W ·) (by omega))

/-- Below central weight (`k < w`), `primitiveGraded` vanishes. -/
@[simp] theorem primitiveGraded_of_lt {k : ℤ} (h : k < w) : N.primitiveGraded W hN w k = ⊥ := by
  simp [primitiveGraded_def, h]

/-- For `w ≤ k`, `primitiveGraded` is the kernel of `Gr^W_k(N ^ ((k - w).toNat + 1))`. -/
theorem primitiveGraded_of_le {k : ℤ} (h : w ≤ k) : N.primitiveGraded W hN w k =
    LinearMap.ker (weightFiltrationGradedPow N W hN ((k - w).toNat + 1) k) := by
  simp [primitiveGraded_def, not_lt.2 h]

/-- Membership characterization of `primitiveGraded` in weight `k : ℤ`. -/
@[grind =] theorem mem_primitiveGraded_iff {k : ℤ} {u : LinearMap.filtrationGraded W k} :
    u ∈ N.primitiveGraded W hN w k ↔ if k < w then u = 0
      else weightFiltrationGradedPow N W hN ((k - w).toNat + 1) k u = 0 := by
  by_cases h : k < w <;> simp [primitiveGraded_def, h]
end PrimitiveLemmas
/-- At weight `w + r` (`r : ℕ`), `primitiveGraded` coincides with `primitiveGradedPos`. -/
@[simp] theorem primitiveGraded_add_nat (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (w : ℤ) (r : ℕ) :
    N.primitiveGraded W hN w (w + r) = N.primitiveGradedPos W hN w r := by
  ext u; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  rw [primitiveGraded_of_le (by omega), LinearMap.mem_ker, weightFiltrationGradedPow_mk,
    Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
    Submodule.subtype_apply, mk_mem_primitiveGradedPos_iff,
    show (w + (r : ℤ) - w).toNat = r by omega]
  exact eq_iff_iff.1 (congrArg ((N ^ (r + 1)) (x : V) ∈ W ·) (by push_cast; omega))
end PrimitiveDefs
namespace JordanChainBasis
section PrimitiveBasis
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {N : End R V} {ι : Type*}
private def primChainIdx (c : N.JordanChainBasis ι) (w : ℤ) (r : ℕ)
    (a : {α : ι // c.len α = r + 1}) :
    {p : Σ α : ι, Fin (c.len α) // w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = w + r} :=
  ⟨⟨a.1, ⟨0, c.len_pos a.1⟩⟩, by dsimp only; have := a.2; omega⟩

private lemma injective_primChainIdx (c : N.JordanChainBasis ι) (w : ℤ) (r : ℕ) :
    Function.Injective (c.primChainIdx w r) := by
  rintro ⟨α₁, _⟩ ⟨α₂, _⟩ h; exact Subtype.ext (congrArg (fun q ↦ q.1.1) h)

private lemma gradedBasis_primChainIdx_mem (c : N.JordanChainBasis ι) (w : ℤ) (r : ℕ)
    (a : {α : ι // c.len α = r + 1}) :
    c.monodromyWeightGradedBasis w (w + r) (c.primChainIdx w r a) ∈
      N.primitiveGradedPos (N.monodromyWeightFiltration w)
        (N.map_monodromyWeightFiltration_le w) w r := by
  rw [monodromyWeightGradedBasis_apply, mk_mem_primitiveGradedPos_iff]
  change (N ^ (r + 1)) (c.basis ⟨a.1, ⟨0, c.len_pos a.1⟩⟩) ∈ _
  rw [c.pow_apply_basis (r + 1) a.1 ⟨0, c.len_pos a.1⟩]
  split_ifs with hlt; · (have ha := a.2; dsimp only at hlt; omega)
  exact zero_mem _

private noncomputable def primBasisVec (c : N.JordanChainBasis ι) (w : ℤ) (r : ℕ)
    (a : {α : ι // c.len α = r + 1}) : N.primitiveGradedPos (N.monodromyWeightFiltration w)
      (N.map_monodromyWeightFiltration_le w) w r :=
  ⟨c.monodromyWeightGradedBasis w (w + r) (c.primChainIdx w r a),
    c.gradedBasis_primChainIdx_mem w r a⟩

private lemma linearIndependent_primBasisVec (c : N.JordanChainBasis ι) (w : ℤ) (r : ℕ) :
    LinearIndependent R (c.primBasisVec w r) :=
  LinearIndependent.of_comp (N.primitiveGradedPos _ _ w r).subtype
    ((c.monodromyWeightGradedBasis w (w + r)).linearIndependent.comp
      (c.primChainIdx w r) (c.injective_primChainIdx w r))

private lemma top_le_span_primBasisVec (c : N.JordanChainBasis ι) (w : ℤ) (r : ℕ) :
    (⊤ : Submodule R (N.primitiveGradedPos (N.monodromyWeightFiltration w)
      (N.map_monodromyWeightFiltration_le w) w r)) ≤
      Submodule.span R (Set.range (c.primBasisVec w r)) := by
  classical
  intro u _; let B₁ := c.monodromyWeightGradedBasis w (w + r)
  let B₂ := c.monodromyWeightGradedBasis w (w - r - 2)
  let ψ := weightFiltrationGradedMap N (N.monodromyWeightFiltration w) (r + 1) (w + r) (w - r - 2)
    (map_pow_le_of_map_sub_two_le (N.map_monodromyWeightFiltration_le w) (r + 1)
      (by push_cast; omega))
    (map_pow_le_of_map_sub_two_le (N.map_monodromyWeightFiltration_le w) (r + 1)
      (by push_cast; omega))
  have hψ_basis (q : {p : Σ α : ι, Fin (c.len α) //
      w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = w + r}) :
      ψ (B₁ q) = if h : (q.1.2 : ℕ) + (r + 1) < c.len q.1.1 then
        B₂ ⟨⟨q.1.1, ⟨(q.1.2 : ℕ) + (r + 1), h⟩⟩, by dsimp only; have := q.2; push_cast; omega⟩
      else 0 := by
    rcases q with ⟨⟨α, b⟩, _⟩; rw [monodromyWeightGradedBasis_apply, weightFiltrationGradedMap_mk]
    split_ifs with h
    · rw [monodromyWeightGradedBasis_apply]; exact congrArg Submodule.Quotient.mk (Subtype.ext <| by
        change (N ^ (r + 1)) (c.basis ⟨α, b⟩) = c.basis ⟨α, ⟨(b : ℕ) + (r + 1), h⟩⟩
        rw [c.pow_apply_basis (r + 1) α b]; simp [h])
    · rw [Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.subtype_apply]
      change (N ^ (r + 1)) (c.basis ⟨α, b⟩) ∈ _; rw [c.pow_apply_basis (r + 1) α b]; simp [h]
  have hlin := B₁.linearCombination_repr u.1
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
  have hb_zero : ∀ q ∈ (B₁.repr u.1).support, (q.1.2 : ℕ) = 0 := by
    rintro ⟨⟨α₁, ⟨b₁, hb₁⟩⟩, hwt₁⟩ hq; by_contra hb0; dsimp only at hb0 hwt₁ ⊢
    have hlt : b₁ + (r + 1) < c.len α₁ := by omega
    let q' : {p : Σ α : ι, Fin (c.len α) //
        w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = w - r - 2} :=
      ⟨⟨α₁, ⟨b₁ + (r + 1), hlt⟩⟩, by dsimp only; push_cast; omega⟩
    have h0 : B₂.coord q' (ψ u.1) = 0 := by rw [mem_primitiveGradedPos_iff.1 u.2, map_zero]
    rw [← hlin, map_sum, map_sum, Finset.sum_eq_single ⟨⟨α₁, ⟨b₁, hb₁⟩⟩, hwt₁⟩] at h0
    · rw [map_smul, map_smul, hψ_basis] at h0
      simp only [hlt, ↓reduceDIte, Module.Basis.coord_apply, Module.Basis.repr_self,
        smul_eq_mul] at h0
      have hsame : (⟨⟨α₁, ⟨b₁ + (r + 1), hlt⟩⟩, by dsimp only; push_cast; omega⟩ :
          {p : Σ α : ι, Fin (c.len α) //
            w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = w - r - 2}) = q' := rfl
      rw [hsame, Finsupp.single_eq_same, mul_one] at h0; exact (Finsupp.mem_support_iff.1 hq) h0
    · rintro ⟨⟨α₂, ⟨b₂, hb₂⟩⟩, hwt₂⟩ _ hq₂
      rw [map_smul, map_smul, hψ_basis]; dsimp only; split_ifs with hlt₂
      · rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne, smul_zero]
        intro heq; apply hq₂; have hα : α₂ = α₁ := congrArg (fun x ↦ x.1.1) heq.symm; subst hα
        have hb_eq : b₂ + (r + 1) = b₁ + (r + 1) := by
          simpa only [q'] using congrArg (fun x ↦ (x.1.2 : ℕ)) heq.symm
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext (show b₂ = b₁ by omega))))
      · rw [map_zero, smul_zero]
    · exact fun hnot ↦ absurd hq hnot
  let liftQ (q : {p : Σ α : ι, Fin (c.len α) //
      w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = w + r}) :
      N.primitiveGradedPos (N.monodromyWeightFiltration w)
        (N.map_monodromyWeightFiltration_le w) w r :=
    if h : c.len q.1.1 = r + 1 then c.primBasisVec w r ⟨q.1.1, h⟩ else 0
  have hu_eq : u = ∑ q ∈ (B₁.repr u.1).support, (B₁.repr u.1 q) • liftQ q := by
    apply Subtype.ext; symm
    refine (Submodule.coe_sum _ _ _).trans ((Finset.sum_congr rfl fun q hq ↦ ?_).trans hlin)
    rcases q with ⟨⟨α, ⟨b, hb⟩⟩, hwt⟩
    have hb0 : b = 0 := hb_zero _ hq; subst hb0
    have hlen : c.len α = r + 1 := by dsimp only at hwt; omega
    rw [SetLike.val_smul]; simp [liftQ, hlen]; rfl
  rw [hu_eq]; refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ ?_
  dsimp only [liftQ]; split_ifs with hlen
  exacts [Submodule.subset_span ⟨⟨q.1.1, hlen⟩, rfl⟩, zero_mem _]

/-- For a Jordan-chain basis `c` of `N`, the cosets of chain heads `c.head α` of length `r + 1`
form an `R`-basis of `P_{w + r}(N, M(N, w))`. -/
noncomputable def primitiveGradedPosBasis (c : N.JordanChainBasis ι) (w : ℤ) (r : ℕ) :
    Module.Basis {α : ι // c.len α = r + 1} R (N.primitiveGradedPos (N.monodromyWeightFiltration w)
      (N.map_monodromyWeightFiltration_le w) w r) :=
  Module.Basis.mk (c.linearIndependent_primBasisVec w r) (c.top_le_span_primBasisVec w r)

/-- Coercion of a `primitiveGradedPosBasis` vector into `Gr^{M(N, w)}_{w + r} V` is the coset of
the corresponding Jordan-chain head `c.head a.1`. -/
@[simp] theorem coe_primitiveGradedPosBasis_apply (c : N.JordanChainBasis ι) (w : ℤ) (r : ℕ)
    (a : {α : ι // c.len α = r + 1}) :
    ((c.primitiveGradedPosBasis w r a :
      LinearMap.filtrationGraded (N.monodromyWeightFiltration w) (w + r))) =
      Submodule.Quotient.mk ⟨c.head a.1, by
        have hmem := c.basis_mem_monodromyWeightFiltration (w := w) (k := w + r)
          (p := ⟨a.1, ⟨0, c.len_pos a.1⟩⟩) (by dsimp only; have := a.2; omega)
        simpa using hmem⟩ := by
  rw [primitiveGradedPosBasis, Module.Basis.mk_apply, primBasisVec, Submodule.coe_mk,
    monodromyWeightGradedBasis_apply]
  congr 1; apply Subtype.ext; change c.basis ⟨a.1, ⟨0, c.len_pos a.1⟩⟩ = c.head a.1; simp
end PrimitiveBasis
end JordanChainBasis
/-! ### 3. Lower Lefschetz injectivity and two-step splitting -/
section LefschetzInjective
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
  {N : End R V} {w : ℤ} {W : ℤ → Submodule R V}
/-- **Lower Lefschetz injectivity**: for `j ≤ r`, `Gr^W_{w + r}(N ^ j)` is injective. -/
theorem _root_.LinearMap.IsMonodromyWeightFiltration.injective_weightFiltrationGradedMap
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) {r j : ℕ} (hjr : j ≤ r) {l : ℤ}
    (hl : l = w + (r : ℤ) - 2 * (j : ℤ))
    (hkl : (W (w + r)).map (N ^ j) ≤ W l) (hkl' : (W (w + r - 1)).map (N ^ j) ≤ W (l - 1)) :
    Function.Injective (weightFiltrationGradedMap N W j (w + r) l hkl hkl') := by
  have hcomp : lefschetzGradedMap N W hW.map_le w r =
      weightFiltrationGradedMap N W (r - j) l (w - r)
        (map_pow_le_of_map_sub_two_le hW.map_le (r - j) (by omega))
        (map_pow_le_of_map_sub_two_le hW.map_le (r - j) (by omega)) ∘ₗ
      weightFiltrationGradedMap N W j (w + r) l hkl hkl' := by
    apply LinearMap.ext; intro q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [lefschetzGradedMap_mk, LinearMap.comp_apply, weightFiltrationGradedMap_mk,
      weightFiltrationGradedMap_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext <| by
      change (N ^ r) (x : V) = (N ^ (r - j)) ((N ^ j) (x : V))
      rw [← _root_.mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hjr])
  exact Function.Injective.of_comp (f := weightFiltrationGradedMap N W (r - j) l (w - r) _ _)
    (by
      rw [← LinearMap.coe_comp, ← hcomp, lefschetzGradedMap_eq_monodromyGradedMap]
      exact (hW.bijective_graded r).1)

/-- Specialization of `injective_weightFiltrationGradedMap` to `weightFiltrationGradedPow`. -/
theorem _root_.LinearMap.IsMonodromyWeightFiltration.injective_weightFiltrationGradedPow
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) {r j : ℕ} (hjr : j ≤ r) :
    Function.Injective (weightFiltrationGradedPow N W hW.map_le j (w + r)) := by
  rw [weightFiltrationGradedPow_def]; exact hW.injective_weightFiltrationGradedMap hjr rfl _ _

/-- For `j ≤ r`, `Gr^W_{w + r}(N ^ j)` restricts to `P_{w + r}(N, W) ≃ₗ[R] N^j(P_{w + r}(N, W))`. -/
noncomputable def _root_.LinearMap.IsMonodromyWeightFiltration.primitiveGradedPosMapEquiv
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) {r j : ℕ} (hjr : j ≤ r) {l : ℤ}
    (hl : l = w + (r : ℤ) - 2 * (j : ℤ))
    (hkl : (W (w + r)).map (N ^ j) ≤ W l) (hkl' : (W (w + r - 1)).map (N ^ j) ≤ W (l - 1)) :
    N.primitiveGradedPos W hW.map_le w r ≃ₗ[R] (N.primitiveGradedPos W hW.map_le w r).map
      (weightFiltrationGradedMap N W j (w + r) l hkl hkl') :=
  Submodule.equivMapOfInjective _ (hW.injective_weightFiltrationGradedMap hjr hl hkl hkl') _

/-- Coercion of `primitiveGradedPosMapEquiv` to `Gr^W_l V` agrees with `Gr^W_{w + r}(N ^ j)`. -/
@[simp] theorem _root_.LinearMap.IsMonodromyWeightFiltration.coe_primitiveGradedPosMapEquiv_apply
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) {r j : ℕ} (hjr : j ≤ r) {l : ℤ}
    (hl : l = w + (r : ℤ) - 2 * (j : ℤ))
    (hkl : (W (w + r)).map (N ^ j) ≤ W l) (hkl' : (W (w + r - 1)).map (N ^ j) ≤ W (l - 1))
    (u : N.primitiveGradedPos W hW.map_le w r) :
    ((hW.primitiveGradedPosMapEquiv hjr hl hkl hkl' u : LinearMap.filtrationGraded W l)) =
      weightFiltrationGradedMap N W j (w + r) l hkl hkl' u := by rfl

/-- **Two-step primitive-image splitting**: `Gr^W_{w + r} V` splits as `P_{w + r}` and
`range (Gr^W_{w + r + 2}(N))`. -/
theorem _root_.LinearMap.IsMonodromyWeightFiltration.isCompl_primitiveGradedPos_range
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) (r : ℕ)
    (h₁ : (W (w + ↑(r + 2))).map (N ^ 1) ≤ W (w + r))
    (h₂ : (W (w + ↑(r + 2) - 1)).map (N ^ 1) ≤ W (w + r - 1)) :
    IsCompl (N.primitiveGradedPos W hW.map_le w r)
      (LinearMap.range (weightFiltrationGradedMap N W 1 (w + ↑(r + 2)) (w + r) h₁ h₂)) := by
  rw [primitiveGradedPos_def]; apply isCompl_ker_range_of_bijective_comp
  let e := weightFiltrationGradedCongr W (show w - (r : ℤ) - 2 = w - ↑(r + 2) by push_cast; omega)
  have hcomp : e.toLinearMap ∘ₗ (weightFiltrationGradedMap N W (r + 1) (w + r) (w - r - 2)
        (map_pow_le_of_map_sub_two_le hW.map_le (r + 1) (by push_cast; omega))
        (map_pow_le_of_map_sub_two_le hW.map_le (r + 1) (by push_cast; omega)) ∘ₗ
        weightFiltrationGradedMap N W 1 (w + ↑(r + 2)) (w + r) h₁ h₂) =
      lefschetzGradedMap N W hW.map_le w (r + 2) := by
    apply LinearMap.ext; intro q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.comp_apply, LinearMap.comp_apply, weightFiltrationGradedMap_mk,
      weightFiltrationGradedMap_mk, LinearEquiv.coe_coe, weightFiltrationGradedCongr_mk,
      lefschetzGradedMap_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext <| by
      change (N ^ (r + 1)) ((N ^ 1) (x : V)) = (N ^ (r + 2)) (x : V)
      rw [← _root_.mul_apply_eq_comp, ← pow_add])
  have hbij : Function.Bijective ⇑(e.toLinearMap ∘ₗ (weightFiltrationGradedMap N W (r + 1) _ _ _ _
      ∘ₗ weightFiltrationGradedMap N W 1 (w + ↑(r + 2)) (w + r) h₁ h₂)) :=
    hcomp.symm ▸ (lefschetzGradedMap_eq_monodromyGradedMap N W hW.map_le w (r + 2)).symm ▸
      hW.bijective_graded (r + 2)
  exact (e.bijective.of_comp_iff' _).1 hbij
end LefschetzInjective
/-! ### 4. Algebraic Lefschetz primitive decomposition -/
section LefschetzDecomposition
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
/-- The `j`-th Lefschetz summand `N ^ j (P_{k + 2j}(N, W))` inside `Gr^W_k V`. -/
def lefschetzSummand (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (w k : ℤ) (j : ℕ) :
    Submodule R (LinearMap.filtrationGraded W k) :=
  (N.primitiveGraded W hN w (k + 2 * (j : ℤ))).map (weightFiltrationGradedMap N W j (k + 2 * j) k
    (map_pow_le_of_map_sub_two_le hN j (by omega)) (map_pow_le_of_map_sub_two_le hN j (by omega)))

/-- Definitional unfolding of `lefschetzSummand`. -/
theorem lefschetzSummand_def (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (w k : ℤ) (j : ℕ) :
    N.lefschetzSummand W hN w k j = (N.primitiveGraded W hN w (k + 2 * (j : ℤ))).map
      (weightFiltrationGradedMap N W j (k + 2 * (j : ℤ)) k
        (map_pow_le_of_map_sub_two_le hN j (by omega))
        (map_pow_le_of_map_sub_two_le hN j (by omega))) := by rw [lefschetzSummand]

/-- The `j`-th Lefschetz summand `N ^ j (P_{w + r + 2j}(N, W))` inside `Gr^W_{w + r} V`. -/
def lefschetzSummandPos (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (w : ℤ) (r j : ℕ) :
    Submodule R (LinearMap.filtrationGraded W (w + r)) :=
  (N.primitiveGradedPos W hN w (r + 2 * j)).map
    (weightFiltrationGradedMap N W j (w + ↑(r + 2 * j)) (w + r)
      (map_pow_le_of_map_sub_two_le hN j (by push_cast; omega))
      (map_pow_le_of_map_sub_two_le hN j (by push_cast; omega)))

/-- Definitional unfolding of `lefschetzSummandPos`. -/
theorem lefschetzSummandPos_def (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (w : ℤ) (r j : ℕ) :
    N.lefschetzSummandPos W hN w r j = (N.primitiveGradedPos W hN w (r + 2 * j)).map
      (weightFiltrationGradedMap N W j (w + ↑(r + 2 * j)) (w + r)
        (map_pow_le_of_map_sub_two_le hN j (by push_cast; omega))
        (map_pow_le_of_map_sub_two_le hN j (by push_cast; omega))) := by rw [lefschetzSummandPos]

/-- The `0`-th positive-weight Lefschetz summand in weight `w + r` is `P_{w + r}(N, W)`. -/
@[simp] theorem lefschetzSummandPos_zero (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (w : ℤ) (r : ℕ) :
    N.lefschetzSummandPos W hN w r 0 = N.primitiveGradedPos W hN w r := by
  rw [lefschetzSummandPos_def]; dsimp only [Nat.mul_zero, Nat.add_zero]
  rw [weightFiltrationGradedMap_zero, Submodule.map_id]
section SummandLemmas
variable {N : End R V} {W : ℤ → Submodule R V} {hN : ∀ k, (W k).map N ≤ W (k - 2)} {w : ℤ}
/-- Membership in `lefschetzSummand` characterizes the image of `P_{k + 2j}(N, W)` under
`Gr^W_{k + 2j}(N ^ j)`. -/
@[grind =] theorem mem_lefschetzSummand_iff {k : ℤ} {j : ℕ}
    {u : LinearMap.filtrationGraded W k} :
    u ∈ N.lefschetzSummand W hN w k j ↔ ∃ v ∈ N.primitiveGraded W hN w (k + 2 * (j : ℤ)),
      weightFiltrationGradedMap N W j (k + 2 * (j : ℤ)) k
        (map_pow_le_of_map_sub_two_le hN j (by omega))
        (map_pow_le_of_map_sub_two_le hN j (by omega)) v = u := by
  rw [lefschetzSummand_def, Submodule.mem_map]

/-- Membership in `lefschetzSummandPos` characterizes the image of `P_{w + r + 2j}(N, W)` under
`Gr^W_{w + r + 2j}(N ^ j)`. -/
@[grind =] theorem mem_lefschetzSummandPos_iff {r j : ℕ}
    {u : LinearMap.filtrationGraded W (w + r)} :
    u ∈ N.lefschetzSummandPos W hN w r j ↔ ∃ v ∈ N.primitiveGradedPos W hN w (r + 2 * j),
      weightFiltrationGradedMap N W j (w + ↑(r + 2 * j)) (w + r)
        (map_pow_le_of_map_sub_two_le hN j (by push_cast; omega))
        (map_pow_le_of_map_sub_two_le hN j (by push_cast; omega)) v = u := by
  rw [lefschetzSummandPos_def, Submodule.mem_map]

private lemma mem_lefschetzSummand_of_le_iff {k : ℤ} {j s : ℕ}
    (hks : k + 2 * (j : ℤ) = w + (s : ℤ)) {u : LinearMap.filtrationGraded W k} :
    u ∈ N.lefschetzSummand W hN w k j ↔
      ∃ (x : V) (hx : x ∈ W (w + s)), (N ^ (s + 1)) x ∈ W (w - s - 3) ∧
        Submodule.Quotient.mk ⟨(N ^ j) x, Submodule.map_le_iff_le_comap.1
          (map_pow_le_of_map_sub_two_le hN j (by omega)) (hks.symm ▸ hx)⟩ = u := by
  rw [mem_lefschetzSummand_iff]; constructor
  · rintro ⟨v, hv, rfl⟩; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [primitiveGraded_of_le (by omega), LinearMap.mem_ker, weightFiltrationGradedPow_mk,
      Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.subtype_apply, show (k + 2 * (j : ℤ) - w).toNat = s by omega] at hv
    exact ⟨y.1, hks ▸ y.2, (congrArg ((N ^ (s + 1)) y.1 ∈ W ·) (by push_cast; omega)).mp hv,
      by rw [weightFiltrationGradedMap_mk]⟩
  · rintro ⟨x, hx, hprim, rfl⟩
    refine ⟨Submodule.Quotient.mk ⟨x, hks.symm ▸ hx⟩, ?_, by rw [weightFiltrationGradedMap_mk]⟩
    rw [primitiveGraded_of_le (by omega), LinearMap.mem_ker, weightFiltrationGradedPow_mk,
      Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.subtype_apply, show (k + 2 * (j : ℤ) - w).toNat = s by omega]
    exact (congrArg ((N ^ (s + 1)) x ∈ W ·) (by push_cast; omega)).mpr hprim

private lemma mem_lefschetzSummandPos_iff_exists_rep {r j : ℕ}
    {u : LinearMap.filtrationGraded W (w + r)} : u ∈ N.lefschetzSummandPos W hN w r j ↔
      ∃ (x : V) (hx : x ∈ W (w + ↑(r + 2 * j))),
        (N ^ (r + 2 * j + 1)) x ∈ W (w - ↑(r + 2 * j) - 3) ∧
        Submodule.Quotient.mk ⟨(N ^ j) x, Submodule.map_le_iff_le_comap.1
          (map_pow_le_of_map_sub_two_le hN j (by push_cast; omega)) hx⟩ = u := by
  rw [mem_lefschetzSummandPos_iff]; constructor
  · rintro ⟨v, hv, rfl⟩; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact ⟨y.1, y.2, mk_mem_primitiveGradedPos_iff.1 hv, by rw [weightFiltrationGradedMap_mk]⟩
  · rintro ⟨x, hx, hprim, rfl⟩; exact ⟨Submodule.Quotient.mk ⟨x, hx⟩,
      mk_mem_primitiveGradedPos_iff.2 hprim, by rw [weightFiltrationGradedMap_mk]⟩

/-- Whenever `k + j < w`, the `j`-th Lefschetz summand `N ^ j (P_{k + 2j}(N, W))` vanishes. -/
@[simp] theorem lefschetzSummand_eq_bot_of_lt {k : ℤ} {j : ℕ} (hkj : k + (j : ℤ) < w) :
    N.lefschetzSummand W hN w k j = ⊥ := by
  by_cases hlt : k + 2 * (j : ℤ) < w
  · rw [lefschetzSummand_def, primitiveGraded_of_lt hlt, Submodule.map_bot]
  · rw [eq_bot_iff]; rintro _ ⟨u, hu, rfl⟩; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    rw [primitiveGraded_of_le (not_lt.1 hlt), SetLike.mem_coe, LinearMap.mem_ker,
      weightFiltrationGradedPow_mk, Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf,
      Submodule.mem_comap, Submodule.subtype_apply] at hu
    set m : ℕ := (k + 2 * (j : ℤ) - w).toNat + 1
    have hu' : (N ^ m) (x : V) ∈ W (k + 2 * (j : ℤ) - 2 * (m : ℤ) - 1) := hu
    rw [Submodule.mem_bot, weightFiltrationGradedMap_mk, Submodule.Quotient.mk_eq_zero,
      Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply]
    change (N ^ j) (x : V) ∈ W (k - 1)
    rw [show (N ^ j) (x : V) = (N ^ (j - m)) ((N ^ m) (x : V)) by
      rw [← _root_.mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel (show m ≤ j by omega)]]
    exact map_pow_le_of_map_sub_two_le hN (j - m) (by omega) ⟨(N ^ m) (x : V), hu', rfl⟩
end SummandLemmas
/-- At weight `w + r` (`r : ℕ`), `lefschetzSummand` agrees with `lefschetzSummandPos`. -/
@[simp] theorem lefschetzSummand_add_nat (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (w : ℤ) (r j : ℕ) :
    N.lefschetzSummand W hN w (w + r) j = N.lefschetzSummandPos W hN w r j := by
  ext u; rw [mem_lefschetzSummand_of_le_iff (s := r + 2 * j) (by push_cast; omega),
    mem_lefschetzSummandPos_iff_exists_rep]

/-- Identification of `lefschetzSummand` in weight `w - r` at `r + m` with `N ^ (r + m) (P_•)`. -/
theorem lefschetzSummand_sub_nat_add (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (w : ℤ) (r m : ℕ) :
    N.lefschetzSummand W hN w (w - r) (r + m) = (N.primitiveGradedPos W hN w (r + 2 * m)).map
      (weightFiltrationGradedMap N W (r + m) (w + ↑(r + 2 * m)) (w - r)
        (map_pow_le_of_map_sub_two_le hN (r + m) (by push_cast; omega))
        (map_pow_le_of_map_sub_two_le hN (r + m) (by push_cast; omega))) := by
  ext u; rw [mem_lefschetzSummand_of_le_iff (s := r + 2 * m) (by push_cast; omega),
    Submodule.mem_map]; constructor
  · rintro ⟨x, hx, hprim, rfl⟩; exact ⟨Submodule.Quotient.mk ⟨x, hx⟩,
      mk_mem_primitiveGradedPos_iff.2 hprim, by rw [weightFiltrationGradedMap_mk]⟩
  · rintro ⟨v, hv, rfl⟩; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact ⟨x.1, x.2, mk_mem_primitiveGradedPos_iff.1 hv, by rw [weightFiltrationGradedMap_mk]⟩
section MonodromyDecomp
variable {N : End R V} {w : ℤ} {W : ℤ → Submodule R V}
/-- **Finite support of Lefschetz summands**: all sufficiently high `lefschetzSummand`s vanish. -/
theorem _root_.LinearMap.IsMonodromyWeightFiltration.exists_lefschetzSummand_eq_bot
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) (k : ℤ) :
    ∃ J : ℕ, ∀ j ≥ J, N.lefschetzSummand W hW.map_le w k j = ⊥ := by
  obtain ⟨k₁, hk₁⟩ := hW.exists_top; refine ⟨(k₁ - k).toNat + 1, fun j hj ↦ ?_⟩
  have hsub := subsingleton_weightFiltrationGraded_of_eq_top hW.monotone hk₁
    (show k₁ < k + 2 * (j : ℤ) by omega)
  rw [eq_bot_iff]; rintro _ ⟨u, _, rfl⟩; rw [hsub.elim u 0, map_zero]; exact zero_mem _

/-- Finite support of `lefschetzSummandPos` at weight `w + r`. -/
theorem _root_.LinearMap.IsMonodromyWeightFiltration.exists_lefschetzSummandPos_eq_bot
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) (r : ℕ) :
    ∃ J : ℕ, ∀ j ≥ J, N.lefschetzSummandPos W hW.map_le w r j = ⊥ := by
  simpa only [lefschetzSummand_add_nat] using hW.exists_lefschetzSummand_eq_bot (w + r)

/-- Linear equivalence `P_{w + r + 2j}(N, W) ≃ₗ[R] lefschetzSummandPos N W hW.map_le w r j`. -/
noncomputable def
    _root_.LinearMap.IsMonodromyWeightFiltration.primitiveGradedPosEquivLefschetzSummandPos
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) (r j : ℕ) :
    N.primitiveGradedPos W hW.map_le w (r + 2 * j) ≃ₗ[R]
      N.lefschetzSummandPos W hW.map_le w r j :=
  hW.primitiveGradedPosMapEquiv (r := r + 2 * j) (j := j) (by omega) (by push_cast; omega)
    (map_pow_le_of_map_sub_two_le hW.map_le j (by push_cast; omega))
    (map_pow_le_of_map_sub_two_le hW.map_le j (by push_cast; omega))

/-- Coercion of `primitiveGradedPosEquivLefschetzSummandPos` to `Gr^W_{w + r} V` agrees with
`Gr^W_{w + r + 2j}(N ^ j)`. -/
@[simp] theorem
  _root_.LinearMap.IsMonodromyWeightFiltration.coe_primitiveGradedPosEquivLefschetzSummandPos_apply
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) (r j : ℕ)
    (u : N.primitiveGradedPos W hW.map_le w (r + 2 * j)) :
    ((hW.primitiveGradedPosEquivLefschetzSummandPos r j u :
        LinearMap.filtrationGraded W (w + r))) =
      weightFiltrationGradedMap N W j (w + ↑(r + 2 * j)) (w + r)
        (map_pow_le_of_map_sub_two_le hW.map_le j (by push_cast; omega))
        (map_pow_le_of_map_sub_two_le hW.map_le j (by push_cast; omega)) u := by rfl

/-- For `w ≤ k + j`, `Gr^W_{k + 2j}(N ^ j)` restricts to
`P_{k + 2j}(N, W) ≃ₗ[R] lefschetzSummand N W hW.map_le w k j`. -/
noncomputable def _root_.LinearMap.IsMonodromyWeightFiltration.primitiveGradedEquivLefschetzSummand
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) {k : ℤ} {j : ℕ} (hkj : w ≤ k + (j : ℤ)) :
    N.primitiveGraded W hW.map_le w (k + 2 * (j : ℤ)) ≃ₗ[R]
      N.lefschetzSummand W hW.map_le w k j :=
  Submodule.equivMapOfInjective _
    (by
      set r' : ℕ := (k + 2 * (j : ℤ) - w).toNat
      let e := weightFiltrationGradedCongr W (show k + 2 * (j : ℤ) = w + (r' : ℤ) by omega)
      have hcomp : weightFiltrationGradedMap N W j (k + 2 * (j : ℤ)) k
          (map_pow_le_of_map_sub_two_le hW.map_le j (by omega))
          (map_pow_le_of_map_sub_two_le hW.map_le j (by omega)) =
          weightFiltrationGradedMap N W j (w + r') k
            (map_pow_le_of_map_sub_two_le hW.map_le j (by omega))
            (map_pow_le_of_map_sub_two_le hW.map_le j (by omega)) ∘ₗ e.toLinearMap := by
        apply LinearMap.ext; intro q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, weightFiltrationGradedCongr_mk,
          weightFiltrationGradedMap_mk, weightFiltrationGradedMap_mk]
      rw [hcomp, LinearMap.coe_comp]
      exact (hW.injective_weightFiltrationGradedMap (r := r') (j := j) (by omega)
        (by omega) _ _).comp e.injective) _

/-- Coercion of `primitiveGradedEquivLefschetzSummand` to `Gr^W_k V` agrees with
`Gr^W_{k + 2j}(N ^ j)`. -/
@[simp] theorem
    _root_.LinearMap.IsMonodromyWeightFiltration.coe_primitiveGradedEquivLefschetzSummand_apply
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) {k : ℤ} {j : ℕ} (hkj : w ≤ k + (j : ℤ))
    (u : N.primitiveGraded W hW.map_le w (k + 2 * (j : ℤ))) :
    ((hW.primitiveGradedEquivLefschetzSummand hkj u : LinearMap.filtrationGraded W k)) =
      weightFiltrationGradedMap N W j (k + 2 * (j : ℤ)) k
        (map_pow_le_of_map_sub_two_le hW.map_le j (by omega))
        (map_pow_le_of_map_sub_two_le hW.map_le j (by omega)) u := by rfl

/-- **Positive-weight Lefschetz primitive decomposition**: `Gr^W_{w + r} V` is the internal direct
sum `⨁_{j : ℕ} N ^ j (P_{w + r + 2j}(N, W))`. -/
theorem _root_.LinearMap.IsMonodromyWeightFiltration.isInternal_lefschetzSummandPos
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) (r : ℕ) :
    DirectSum.IsInternal (N.lefschetzSummandPos W hW.map_le w r) := by
  obtain ⟨k₁, hk₁⟩ := hW.exists_top; set M : ℕ := (k₁ + 1 - w).toNat
  suffices ∀ (d r' : ℕ), M - d ≤ r' →
      DirectSum.IsInternal (N.lefschetzSummandPos W hW.map_le w r') from this M r (by omega)
  intro d; induction d with
  | zero =>
      intro r' hr'
      have hsub := subsingleton_weightFiltrationGraded_of_eq_top hW.monotone hk₁
        (show k₁ < w + (r' : ℤ) by omega)
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      refine ⟨iSupIndep_def.2 fun j ↦ disjoint_iff_inf_le.2 fun x _ ↦ ?_,
        top_unique fun x _ ↦ ?_⟩ <;> (rw [hsub.elim x 0]; exact zero_mem _)
  | succ d ih =>
      intro r' hr'
      by_cases hge : M - d ≤ r'
      · exact ih r' hge
      · have ih_step := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
          (ih (r' + 2) (by omega))
        let φ := weightFiltrationGradedMap N W 1 (w + ↑(r' + 2)) (w + r')
          (map_pow_le_of_map_sub_two_le hW.map_le 1 (by push_cast; omega))
          (map_pow_le_of_map_sub_two_le hW.map_le 1 (by push_cast; omega))
        have hφ_inj : Function.Injective φ :=
          hW.injective_weightFiltrationGradedMap (r := r' + 2) (j := 1) (by omega)
            (by push_cast; omega) _ _
        have hmap_succ (m : ℕ) : (N.lefschetzSummandPos W hW.map_le w (r' + 2) m).map φ =
            N.lefschetzSummandPos W hW.map_le w r' (m + 1) := by
          ext u; rw [Submodule.mem_map, mem_lefschetzSummandPos_iff_exists_rep]
          have hr_eq : r' + 2 + 2 * m = r' + 2 * (m + 1) := by omega
          constructor
          · rintro ⟨v, hv, rfl⟩
            obtain ⟨x, hx, hprim, rfl⟩ := mem_lefschetzSummandPos_iff_exists_rep.1 hv
            refine ⟨x, hr_eq ▸ hx, hr_eq ▸ hprim, ?_⟩; rw [weightFiltrationGradedMap_mk]
            exact congrArg Submodule.Quotient.mk (Subtype.ext <| by
              change (N ^ (m + 1)) x = (N ^ 1) ((N ^ m) x)
              rw [add_comm, pow_add, _root_.mul_apply_eq_comp])
          · rintro ⟨x, hx, hprim, rfl⟩
            refine ⟨Submodule.Quotient.mk ⟨(N ^ m) x, Submodule.map_le_iff_le_comap.1
                (map_pow_le_of_map_sub_two_le hW.map_le m (by push_cast; omega))
                (hr_eq.symm ▸ hx)⟩,
              mem_lefschetzSummandPos_iff_exists_rep.2 ⟨x, hr_eq.symm ▸ hx, hr_eq.symm ▸ hprim,
                rfl⟩, ?_⟩
            rw [weightFiltrationGradedMap_mk]
            exact congrArg Submodule.Quotient.mk (Subtype.ext <| by
              change (N ^ 1) ((N ^ m) x) = (N ^ (m + 1)) x
              rw [← _root_.mul_apply_eq_comp, ← pow_add, add_comm])
        have hind_succ : iSupIndep
            (fun m ↦ N.lefschetzSummandPos W hW.map_le w r' (m + 1)) := by
          simpa only [hmap_succ] using iSupIndep_map_of_injective ih_step.1 hφ_inj
        have hsup_succ : (⨆ m, N.lefschetzSummandPos W hW.map_le w r' (m + 1)) =
            LinearMap.range φ := by
          simp_rw [← hmap_succ, ← Submodule.map_iSup, ih_step.2, Submodule.map_top]
        refine isInternal_nat_of_succ hind_succ ?_
        rw [lefschetzSummandPos_zero, hsup_succ]; exact hW.isCompl_primitiveGradedPos_range r' _ _

/-- **Negative-weight Lefschetz primitive decomposition** (`m : ℕ` form via `lefschetzSummand`):
`Gr^W_{w - r} V = ⨁_{m : ℕ} lefschetzSummand N W hW.map_le w (w - r) (r + m)`. -/
theorem _root_.LinearMap.IsMonodromyWeightFiltration.isInternal_lefschetzSummand_sub_nat
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) (r : ℕ) :
    DirectSum.IsInternal (fun m : ℕ ↦ N.lefschetzSummand W hW.map_le w (w - r) (r + m)) := by
  have hmap := isInternal_map_equiv (hW.isInternal_lefschetzSummandPos r)
    (hW.monodromyGradedEquiv r)
  refine isInternal_reindex (Equiv.refl ℕ) (fun m ↦ ?_) hmap; rw [Equiv.refl_apply]; ext u
  rw [mem_lefschetzSummand_of_le_iff (s := r + 2 * m) (by push_cast; omega), Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hprim, rfl⟩
    refine ⟨Submodule.Quotient.mk ⟨(N ^ m) x, Submodule.map_le_iff_le_comap.1
        (map_pow_le_of_map_sub_two_le hW.map_le m (by push_cast; omega)) hx⟩,
      mem_lefschetzSummandPos_iff_exists_rep.2 ⟨x, hx, hprim, rfl⟩, ?_⟩
    rw [LinearEquiv.coe_coe, LinearMap.IsMonodromyWeightFiltration.monodromyGradedEquiv_apply,
      LinearMap.monodromyGradedMap_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext <| by
      change (N ^ r) ((N ^ m) x) = (N ^ (r + m)) x; rw [← _root_.mul_apply_eq_comp, ← pow_add])
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨x, hx, hprim, rfl⟩ := mem_lefschetzSummandPos_iff_exists_rep.1 hv
    refine ⟨x, hx, hprim, ?_⟩
    rw [LinearEquiv.coe_coe, LinearMap.IsMonodromyWeightFiltration.monodromyGradedEquiv_apply,
      LinearMap.monodromyGradedMap_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext <| by
      change (N ^ (r + m)) x = (N ^ r) ((N ^ m) x); rw [pow_add, _root_.mul_apply_eq_comp])

/-- **Negative-weight Lefschetz primitive decomposition** (`P_{w + r + 2m}` image form). -/
theorem _root_.LinearMap.IsMonodromyWeightFiltration.isInternal_map_primitiveGradedPos_sub_nat
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) (r : ℕ) :
    DirectSum.IsInternal (fun m : ℕ ↦ (N.primitiveGradedPos W hW.map_le w (r + 2 * m)).map
      (weightFiltrationGradedMap N W (r + m) (w + ↑(r + 2 * m)) (w - r)
        (map_pow_le_of_map_sub_two_le hW.map_le (r + m) (by push_cast; omega))
        (map_pow_le_of_map_sub_two_le hW.map_le (r + m) (by push_cast; omega)))) := by
  simpa only [← lefschetzSummand_sub_nat_add] using hW.isInternal_lefschetzSummand_sub_nat r

/-- **Algebraic Lefschetz primitive decomposition** in arbitrary weight `k : ℤ`:
`Gr^W_k V = ⨁_{j : ℕ, w ≤ k + j} N ^ j (P_{k + 2j}(N, W))`. -/
theorem _root_.LinearMap.IsMonodromyWeightFiltration.isInternal_lefschetzSummand
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) (k : ℤ) : DirectSum.IsInternal
      (fun j : {j : ℕ // w ≤ k + (j : ℤ)} ↦ N.lefschetzSummand W hW.map_le w k j.1) := by
  rcases le_or_gt w k with hwk | hkw
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = w + r := ⟨(k - w).toNat, by omega⟩
    let σ : {j : ℕ // w ≤ w + (r : ℤ) + (j : ℤ)} ≃ ℕ :=
      ⟨Subtype.val, fun j ↦ ⟨j, by omega⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact isInternal_reindex σ (fun j ↦ lefschetzSummand_add_nat N W hW.map_le w r j.1)
      (hW.isInternal_lefschetzSummandPos r)
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = w - r := ⟨(w - k).toNat, by omega⟩
    let σ : {j : ℕ // w ≤ w - (r : ℤ) + (j : ℤ)} ≃ ℕ :=
      ⟨fun j ↦ j.1 - r, fun m ↦ ⟨r + m, by omega⟩,
        fun j ↦ Subtype.ext (by dsimp only; have := j.2; omega), fun _ ↦ by dsimp only; omega⟩
    refine isInternal_reindex σ (fun j ↦ ?_) (hW.isInternal_lefschetzSummand_sub_nat r)
    congr 1; change j.1 = r + (j.1 - r); have := j.2; omega
end MonodromyDecomp
end LefschetzDecomposition
/-! ### 5. Primitive dimensions and Jordan block multiplicities -/
section PrimitiveDimension
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
/-- **Primitive dimension equals Jordan block multiplicity**: `finrank K P_{w + r}(N, M(N, w))`
equals the multiplicity of block size `r + 1` in `N.jordanPartition hN`. -/
theorem finrank_primitiveGradedPos_eq_count_jordanPartition {N : End K V} (hN : IsNilpotent N)
    (w : ℤ) (r : ℕ) : Module.finrank K (N.primitiveGradedPos (N.monodromyWeightFiltration w)
      (N.map_monodromyWeightFiltration_le w) w r) =
      (N.jordanPartition hN).parts.count (r + 1) := by
  obtain ⟨ι, _, ⟨c⟩⟩ := exists_jordanChainBasis hN; classical
  rw [Module.finrank_eq_card_basis (c.primitiveGradedPosBasis w r), c.jordanPartition_eq hN,
    c.count_partition_parts, Fintype.card_subtype]

/-- **Kernel-dimension formula for primitive graded pieces** (`ℕ`-subtraction form). -/
theorem finrank_primitiveGradedPos_eq_ker_sub {N : End K V} (hN : IsNilpotent N) (w : ℤ) (r : ℕ) :
    Module.finrank K (N.primitiveGradedPos (N.monodromyWeightFiltration w)
      (N.map_monodromyWeightFiltration_le w) w r) =
      (Module.finrank K (LinearMap.ker (N ^ (r + 1))) -
        Module.finrank K (LinearMap.ker (N ^ r))) -
      (Module.finrank K (LinearMap.ker (N ^ (r + 2))) -
        Module.finrank K (LinearMap.ker (N ^ (r + 1)))) := by
  rw [finrank_primitiveGradedPos_eq_count_jordanPartition hN w r,
    N.count_jordanPartition_parts_succ hN r]

/-- **Kernel-dimension formula for primitive graded pieces** (`ℤ`-cast second-difference form). -/
theorem natCast_finrank_primitiveGradedPos_eq {N : End K V} (hN : IsNilpotent N) (w : ℤ) (r : ℕ) :
    (Module.finrank K (N.primitiveGradedPos (N.monodromyWeightFiltration w)
      (N.map_monodromyWeightFiltration_le w) w r) : ℤ) =
      2 * (Module.finrank K (LinearMap.ker (N ^ (r + 1))) : ℤ) -
        Module.finrank K (LinearMap.ker (N ^ r)) -
        Module.finrank K (LinearMap.ker (N ^ (r + 2))) := by
  obtain ⟨ι, _, ⟨c⟩⟩ := exists_jordanChainBasis hN; classical
  have h1 := c.finrank_ker_pow_succ r
  have h2 : Module.finrank K (LinearMap.ker (N ^ (r + 2))) =
      Module.finrank K (LinearMap.ker (N ^ (r + 1))) +
        (Finset.univ.filter fun i : ι ↦ r + 1 < c.len i).card := c.finrank_ker_pow_succ (r + 1)
  have hle : (Finset.univ.filter fun i : ι ↦ r + 1 < c.len i).card ≤
      (Finset.univ.filter fun i : ι ↦ r < c.len i).card :=
    Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  rw [finrank_primitiveGradedPos_eq_ker_sub hN w r]; omega

/-- **Graded dimension as finite sum of primitive dimensions**:
`finrank K Gr^{M(N, w)}_{w + r} V = ∑ᶠ j : ℕ, finrank K P_{w + r + 2j}(N, M(N, w))`. -/
theorem finrank_weightFiltrationGraded_add_nat_eq_finsum {N : End K V} (hN : IsNilpotent N)
    (w : ℤ) (r : ℕ) :
    Module.finrank K (LinearMap.filtrationGraded (N.monodromyWeightFiltration w) (w + r)) =
      ∑ᶠ j : ℕ, Module.finrank K (N.primitiveGradedPos (N.monodromyWeightFiltration w)
        (N.map_monodromyWeightFiltration_le w) w (r + 2 * j)) := by
  obtain ⟨ι, _, ⟨c⟩⟩ := exists_jordanChainBasis hN; classical
  let J : ℕ := (∑ α : ι, c.len α) + 1
  have hsupp : Function.support
      (fun j : ℕ ↦ Module.finrank K (N.primitiveGradedPos (N.monodromyWeightFiltration w)
        (N.map_monodromyWeightFiltration_le w) w (r + 2 * j))) ⊆ ↑(Finset.range J) := by
    intro j hj; rw [Function.mem_support,
      Module.finrank_eq_card_basis (c.primitiveGradedPosBasis w (r + 2 * j))] at hj
    rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge
    refine hj (Fintype.card_eq_zero_iff.2 ⟨fun ⟨α, hα⟩ ↦ ?_⟩)
    have hle := Finset.single_le_sum (fun β _ ↦ Nat.zero_le (c.len β)) (Finset.mem_univ α); omega
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    Module.finrank_eq_card_basis (c.monodromyWeightGradedBasis w (w + r)),
    ← Fin.sum_univ_eq_sum_range]
  have hsum_card : (∑ j : Fin J, Module.finrank K (N.primitiveGradedPos
      (N.monodromyWeightFiltration w) (N.map_monodromyWeightFiltration_le w) w (r + 2 * j.1))) =
      Fintype.card (Σ j : Fin J, {α : ι // c.len α = r + 2 * j.1 + 1}) := by
    rw [Fintype.card_sigma]; exact Finset.sum_congr rfl fun j _ ↦
      Module.finrank_eq_card_basis (c.primitiveGradedPosBasis w (r + 2 * j.1))
  rw [hsum_card]; refine Fintype.card_congr
    { toFun := fun q ↦
        have hjlt : (q.1.2 : ℕ) < J := by
          have hle := Finset.single_le_sum (fun β _ ↦ Nat.zero_le (c.len β)) (Finset.mem_univ q.1.1)
          have hlt := q.1.2.2; omega
        ⟨⟨q.1.2.1, hjlt⟩, ⟨q.1.1, by dsimp only; have := q.2; omega⟩⟩
      invFun := fun ⟨j, a⟩ ↦
        ⟨⟨a.1, ⟨j.1, by have := a.2; omega⟩⟩, by dsimp only; have := a.2; omega⟩
      left_inv := fun _ ↦ Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
      right_inv := fun ⟨_, _⟩ ↦ Sigma.ext (Fin.ext rfl) (heq_of_eq (Subtype.ext rfl)) }
end PrimitiveDimension
end Module.End

/-! ### 6. Graded Weil form Lefschetz orthogonality and primitive nondegeneracy -/
namespace LinearMap.BilinForm
section LefschetzOrthogonality
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
/-- **Lefschetz summand orthogonality**: for `j ≠ j'`, `lefschetzSummandPos ... r j` and
`lefschetzSummandPos ... r j'` are orthogonal under `Q.gradedWeilForm N W hN_W hOrth r`. -/
theorem gradedWeilForm_eq_zero_of_mem_lefschetzSummandPos
    (Q : LinearMap.BilinForm R V) (N : Module.End R V) (W : ℤ → Submodule R V) {w : ℤ}
    (hN_W : ∀ k, (W k).map N ≤ W (k - 2)) (hOrth : Q.IsWeightOrthogonal W w)
    (hBN : Q.IsInfinitesimalIsometry N) {r j j' : ℕ} (hjj' : j ≠ j')
    {u v : LinearMap.filtrationGraded W (w + r)}
    (hu : u ∈ N.lefschetzSummandPos W hN_W w r j)
    (hv : v ∈ N.lefschetzSummandPos W hN_W w r j') :
    Q.gradedWeilForm N W hN_W hOrth r u v = 0 := by
  obtain ⟨u₀, hu₀, rfl⟩ := Module.End.mem_lefschetzSummandPos_iff.1 hu
  obtain ⟨v₀, hv₀, rfl⟩ := Module.End.mem_lefschetzSummandPos_iff.1 hv
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u₀
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v₀
  have hx_p := Module.End.mk_mem_primitiveGradedPos_iff.1 hu₀
  have hy_p := Module.End.mk_mem_primitiveGradedPos_iff.1 hv₀
  rw [Module.End.weightFiltrationGradedMap_mk, Module.End.weightFiltrationGradedMap_mk,
    gradedWeilForm_mk_mk]
  exact Q.pow_pairing_eq_zero_of_ne N W hN_W hOrth hBN hjj'
    ((show w + ↑(r + 2 * j) = w + (r : ℤ) + 2 * (j : ℤ) by push_cast; omega) ▸ x.2)
    ((show w - ↑(r + 2 * j) - 3 = w - (r : ℤ) - 2 * (j : ℤ) - 3 by push_cast; omega) ▸ hx_p)
    ((show w + ↑(r + 2 * j') = w + (r : ℤ) + 2 * (j' : ℤ) by push_cast; omega) ▸ y.2)
    ((show w - ↑(r + 2 * j') - 3 = w - (r : ℤ) - 2 * (j' : ℤ) - 3 by push_cast; omega) ▸ hy_p)

/-- Submodule-level formulation of Lefschetz orthogonality under `Q.gradedWeilForm`. -/
theorem lefschetzSummandPos_le_orthogonal_gradedWeilForm (Q : LinearMap.BilinForm R V)
    (N : Module.End R V) (W : ℤ → Submodule R V) {w : ℤ} (hN_W : ∀ k, (W k).map N ≤ W (k - 2))
    (hOrth : Q.IsWeightOrthogonal W w) (hBN : Q.IsInfinitesimalIsometry N) {r j j' : ℕ}
    (hjj' : j ≠ j') : N.lefschetzSummandPos W hN_W w r j' ≤
      (Q.gradedWeilForm N W hN_W hOrth r).orthogonal (N.lefschetzSummandPos W hN_W w r j) :=
  fun _ hv _ hu ↦ Q.gradedWeilForm_eq_zero_of_mem_lefschetzSummandPos N W hN_W hOrth hBN hjj' hu hv

/-- **Ring-level primitive nondegeneracy**: if `Q.gradedWeilForm N W hW.map_le hOrth r` is
nondegenerate, so is its restriction to `P_{w + r}(N, W)`. -/
theorem nondegenerate_restrict_primitiveGradedPos (Q : LinearMap.BilinForm R V) {N : Module.End R V}
    {W : ℤ → Submodule R V} {w : ℤ} (hW : LinearMap.IsMonodromyWeightFiltration N w W)
    (hOrth : Q.IsWeightOrthogonal W w) (hBN : Q.IsInfinitesimalIsometry N) {r : ℕ}
    (hQr : (Q.gradedWeilForm N W hW.map_le hOrth r).Nondegenerate) :
    ((Q.gradedWeilForm N W hW.map_le hOrth r).restrict
      (N.primitiveGradedPos W hW.map_le w r)).Nondegenerate := by
  let Qr := Q.gradedWeilForm N W hW.map_le hOrth r
  have hsup := (hW.isInternal_lefschetzSummandPos r).submodule_iSup_eq_top
  constructor
  · intro u hu; apply Subtype.ext; refine hQr.1 u.1 fun v ↦ ?_
    have hle : (⨆ j : ℕ, N.lefschetzSummandPos W hW.map_le w r j) ≤ LinearMap.ker (Qr u.1) :=
      iSup_le fun j x hx ↦ LinearMap.mem_ker.2 <| by
        rcases eq_or_ne j 0 with rfl | hj0
        · rw [Module.End.lefschetzSummandPos_zero] at hx; exact hu ⟨x, hx⟩
        · exact Q.gradedWeilForm_eq_zero_of_mem_lefschetzSummandPos N W hW.map_le hOrth hBN hj0.symm
            (by rw [Module.End.lefschetzSummandPos_zero]; exact u.2) hx
    exact hle (hsup.symm ▸ Submodule.mem_top)
  · intro v hv; apply Subtype.ext; refine hQr.2 v.1 fun u ↦ ?_
    have hle : (⨆ j : ℕ, N.lefschetzSummandPos W hW.map_le w r j) ≤ LinearMap.ker (Qr.flip v.1) :=
      iSup_le fun j x hx ↦ by
        rw [LinearMap.mem_ker, flip_apply]; rcases eq_or_ne j 0 with rfl | hj0
        · rw [Module.End.lefschetzSummandPos_zero] at hx; exact hv ⟨x, hx⟩
        · exact Q.gradedWeilForm_eq_zero_of_mem_lefschetzSummandPos N W hW.map_le hOrth hBN
            hj0 hx (by rw [Module.End.lefschetzSummandPos_zero]; exact v.2)
    exact hle (hsup.symm ▸ Submodule.mem_top)
end LefschetzOrthogonality
section PrimitiveFieldNondegeneracy
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
/-- **Primitive nondegeneracy of the monodromy-twisted graded Weil form** over a field `K`. -/
theorem nondegenerate_restrict_primitiveGradedPos_monodromy {Q : LinearMap.BilinForm K V}
    {N : Module.End K V} (hNil : IsNilpotent N) (hQ : Q.Nondegenerate) (hRefl : Q.IsRefl)
    (hBN : Q.IsInfinitesimalIsometry N) (w : ℤ) (r : ℕ) :
    ((Q.gradedWeilForm N (N.monodromyWeightFiltration w) (N.map_monodromyWeightFiltration_le w)
      (hBN.isWeightOrthogonal_monodromyWeightFiltration w) r).restrict
      (N.primitiveGradedPos (N.monodromyWeightFiltration w)
        (N.map_monodromyWeightFiltration_le w) w r)).Nondegenerate :=
  Q.nondegenerate_restrict_primitiveGradedPos
    (Module.End.isMonodromyWeightFiltration_monodromyWeightFiltration hNil w)
    (hBN.isWeightOrthogonal_monodromyWeightFiltration w) hBN
    (Q.nondegenerate_gradedWeilForm_monodromy hNil hQ hRefl hBN w r)

/-- Specialization of `nondegenerate_restrict_primitiveGradedPos_monodromy` to `(-1) ^ w`-symmetric
forms `Q y x = (w.negOnePow : K) * Q x y`. -/
theorem nondegenerate_restrict_primitiveGradedPos_monodromy_of_symm_weight
    {Q : LinearMap.BilinForm K V} {N : Module.End K V} {w : ℤ} (hNil : IsNilpotent N)
    (hQ : Q.Nondegenerate) (hSymm : ∀ x y, Q y x = (w.negOnePow : K) * Q x y)
    (hBN : Q.IsInfinitesimalIsometry N) (r : ℕ) :
    ((Q.gradedWeilForm N (N.monodromyWeightFiltration w) (N.map_monodromyWeightFiltration_le w)
      (hBN.isWeightOrthogonal_monodromyWeightFiltration w) r).restrict
      (N.primitiveGradedPos (N.monodromyWeightFiltration w)
        (N.map_monodromyWeightFiltration_le w) w r)).Nondegenerate :=
  Q.nondegenerate_restrict_primitiveGradedPos_monodromy hNil hQ
    (fun x y hxy ↦ by rw [hSymm x y, hxy, mul_zero]) hBN w r
end PrimitiveFieldNondegeneracy

/-! ### 7. Non-vacuity and non-tautology witnesses on `ℚ × ℚ` -/
open Module.End in
/-- Positive and negative `[Nontrivial]` witnesses on `ℚ × ℚ`: for `nilpotentProd` at `w = 1`,
`P_2` (`r = 1`) is nontrivial with nondegenerate restricted `gradedWeilForm`, while `P_1 = ⊥`. -/
theorem nondegenerate_restrict_primitiveGradedPos_symplecticProd :
    Nontrivial (nilpotentProd.primitiveGradedPos (nilpotentProd.monodromyWeightFiltration 1)
      (nilpotentProd.map_monodromyWeightFiltration_le 1) 1 1) ∧
    nilpotentProd.primitiveGradedPos (nilpotentProd.monodromyWeightFiltration 1)
      (nilpotentProd.map_monodromyWeightFiltration_le 1) 1 0 = ⊥ ∧
    ((symplecticProd.gradedWeilForm nilpotentProd (nilpotentProd.monodromyWeightFiltration 1)
      (nilpotentProd.map_monodromyWeightFiltration_le 1)
      (isInfinitesimalIsometry_symplecticProd.isWeightOrthogonal_monodromyWeightFiltration 1)
      1).restrict (nilpotentProd.primitiveGradedPos (nilpotentProd.monodromyWeightFiltration 1)
        (nilpotentProd.map_monodromyWeightFiltration_le 1) 1 1)).Nondegenerate := by
  have hsq : nilpotentProd ^ 2 = 0 := LinearMap.ext fun _ ↦ by simp [sq]
  have hNil : IsNilpotent nilpotentProd := ⟨2, hsq⟩
  have hL : symplecticProd.SeparatingLeft := fun u hu ↦
    Prod.ext (by simpa [symplecticProd_apply] using hu (0, 1))
      (by have h := hu (1, 0); simp only [symplecticProd_apply, Prod.snd_zero] at h ⊢; linarith)
  have hNondegen : symplecticProd.Nondegenerate := ⟨hL, fun v hv ↦ hL v fun u ↦ by
    have h := hv u; simp only [symplecticProd_apply] at h ⊢; linarith⟩
  have hk0 : Module.finrank ℚ (LinearMap.ker (nilpotentProd ^ 0)) = 0 := by
    rw [pow_zero, Module.End.one_eq_id, LinearMap.ker_id]; exact finrank_bot ℚ (ℚ × ℚ)
  have hk1 : Module.finrank ℚ (LinearMap.ker (nilpotentProd ^ 1)) = 1 := by
    rw [show LinearMap.ker (nilpotentProd ^ 1) = ℚ ∙ ((0, 1) : ℚ × ℚ) by
      ext ⟨x, y⟩; simp [pow_one, Submodule.mem_span_singleton, Prod.ext_iff, eq_comm]]
    exact finrank_span_singleton (by simp)
  have hk_ge {m : ℕ} (hm : 2 ≤ m) : Module.finrank ℚ (LinearMap.ker (nilpotentProd ^ m)) = 2 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [pow_add, hsq, zero_mul, LinearMap.ker_zero,
      finrank_top, Module.finrank_prod, Module.finrank_self]
  have hr1 : Module.finrank ℚ (nilpotentProd.primitiveGradedPos
      (nilpotentProd.monodromyWeightFiltration 1)
      (nilpotentProd.map_monodromyWeightFiltration_le 1) 1 1) = 1 := by
    rw [finrank_primitiveGradedPos_eq_ker_sub hNil 1 1, hk1, hk_ge (by omega), hk_ge (by omega)]
  have hr0 : Module.finrank ℚ (nilpotentProd.primitiveGradedPos
      (nilpotentProd.monodromyWeightFiltration 1)
      (nilpotentProd.map_monodromyWeightFiltration_le 1) 1 0) = 0 := by
    rw [finrank_primitiveGradedPos_eq_ker_sub hNil 1 0, hk0, hk1, hk_ge (by omega)]
  exact ⟨(Module.finrank_pos_iff (R := ℚ)).1 (by omega), Submodule.finrank_eq_zero.1 hr0,
    symplecticProd.nondegenerate_restrict_primitiveGradedPos_monodromy_of_symm_weight hNil hNondegen
      (fun x y ↦ by simp [symplecticProd_apply]; ring) isInfinitesimalIsometry_symplecticProd 1⟩
end LinearMap.BilinForm
