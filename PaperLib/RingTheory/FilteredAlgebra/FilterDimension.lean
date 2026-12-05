module

public import PaperLib.GroupTheory.Growth.Basic
public import PaperLib.RingTheory.FilteredAlgebra.GelfandKirillov

/-!
# Bavula Return Function and Filter Dimension of Associative Algebras

Develops finite-dimensional unital generating subspaces (`Algebra.IsFGGeneratingSubspace`), the
Bavula return function (`Algebra.returnFunctionENat`, `Algebra.HasFiniteReturn`,
`Algebra.returnFunctionNat`), filter dimension (`Algebra.subspaceReturnGrowth`,
`Algebra.filterDim`), graded degree lower bounds, and `[Nontrivial]` separation witnesses over `ℚ`
and `ℚ[X]`, building on `PaperLib.RingTheory.FilteredAlgebra.GelfandKirillov` and
`PaperLib.GroupTheory.Growth.Basic`.

## Main declarations

- **Generating subspaces**: `Algebra.IsFGGeneratingSubspace`, `isFGGeneratingSubspace_def`,
  `isFGGeneratingSubspace_iff`, `exists_isFGGeneratingSubspace_of_finiteType`,
  `IsFGGeneratingSubspace.{finite,one_mem,iSup_pow_eq_top,mono_pow,exists_mem_pow,exists_pow_le,
  sup_left,finiteType,map_equiv,growthEquiv_finrank,gkDim_eq_subspacePowGrowth}`.
- **Return function**: `Algebra.OneMemTwoSidedSpan`, `oneMemTwoSidedSpan_iff_exists_sum`,
  `oneMemTwoSidedSpan_mono_pow`, `oneMemTwoSidedSpan_mono`, `oneMemTwoSidedSpan_of_le_pow`,
  `oneMemTwoSidedSpan_map_equiv`, `not_oneMemTwoSidedSpan_zero`, `Algebra.returnFunctionENat`,
  `Algebra.HasFiniteReturn`, `Algebra.returnFunctionNat`, `returnFunctionENat_le_coe_iff`,
  `returnFunctionENat_mono`, `returnFunctionNat_mono`, `returnFunctionENat_map_equiv`,
  `isSimpleRing_of_hasFiniteReturn`, `exists_returnFunctionENat_eq_top_of_not_isSimpleRing`,
  `returnFunctionENat_le_mul_of_pow_le`, `hasFiniteReturn_iff_of_isFGGeneratingSubspace`,
  `growthLe_returnFunctionNat_of_isFGGeneratingSubspace`,
  `growthEquiv_returnFunctionNat_of_isFGGeneratingSubspace`.
- **Filter dimension**: `Algebra.subspaceReturnGrowth`, `Algebra.filterDim`,
  `subspaceReturnGrowth_nonneg`, `subspaceReturnGrowth_eq_of_isFGGeneratingSubspace`,
  `filterDim_eq_subspaceReturnGrowth`, `filterDim_nonneg`, `filterDim_congr`,
  `filterDim_eq_top_of_not_hasFiniteReturn`, `filterDim_eq_top_of_not_isSimpleRing`,
  `subspaceReturnGrowth_le_of_bound`, `le_subspaceReturnGrowth_of_frequently_bound`,
  `isBoundedUnder_log_returnFunctionNat`, `isCoboundedUnder_log_returnFunctionNat`,
  `limsup_log_returnFunctionNat_eq_toReal`, `coe_limsup_log_returnFunctionNat_eq`.
- **Graded lower bounds**: `exists_le_iSup_graded_natAbs_le`, `pow_le_iSup_graded_natAbs_le`,
  `natAbs_le_two_mul_of_oneMemTwoSidedSpan`, `one_le_filterDim_of_frequently_homogeneous_mem_pow`,
  `one_le_filterDim_of_exists_not_isNilpotent_homogeneous`,
  `filterDim_eq_top_of_natGraded_exists_ne_zero`,
  `one_le_filterDim_of_natGraded_exists_not_isNilpotent`,
  `exists_isFGGeneratingSubspace_graded_le_pow`, `frequently_ne_bot_of_not_isNilpotent_posIdeal`,
  `one_le_filterDim_of_frequently_ne_bot_gradedSubalgebra`,
  `one_le_filterDim_of_forall_exists_ne_bot_gradedSubalgebra`,
  `one_le_filterDim_of_not_isNilpotent_gradedSubalgebra`.
- **Witnesses**: `isFGGeneratingSubspace_top_field`, `not_isFGGeneratingSubspace_bot`,
  `returnFunctionENat_top_field`, `hasFiniteReturn_top_field`, `filterDim_field_self`,
  `not_isSimpleRing_polynomial`, `not_hasFiniteReturn_polynomial`, `filterDim_polynomial`,
  `filterDim_rat_self`, `filterDim_rat_polynomial`,
  `isFGGeneratingSubspace_and_hasFiniteReturn_rat`, `not_isFGGeneratingSubspace_bot_rat`,
  `not_isSimpleRing_rat_polynomial`.
-/

public section

open Filter
open scoped Polynomial

namespace Algebra

/-! ### Private logarithmic `limsup`, submodule, and graded helpers -/

section Helpers

private lemma sub_mul_le_mul {k A : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    {M₁ M₂ N₁ N₂ : Submodule k A} (h₁ : M₁ ≤ N₁) (h₂ : M₂ ≤ N₂) : M₁ * M₂ ≤ N₁ * N₂ :=
  Submodule.mul_le.mpr fun _ hx _ hy ↦ Submodule.mul_mem_mul (h₁ hx) (h₂ hy)

private lemma map_pow_equiv {k A B : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    [Ring B] [_root_.Algebra k B] (e : A ≃ₐ[k] B) (V : Submodule k A) (n : ℕ) :
    (V.map e.toLinearMap) ^ n = (V ^ n).map e.toLinearMap :=
  (Submodule.map_pow V e.toAlgHom n).symm

private lemma tendsto_const_div_log_atTop (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / Real.log (n : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma log_mul_rpow_div_log {C d : ℝ} (hC : 0 < C) {n : ℕ} (hn : 2 ≤ n) :
    Real.log (C * (n : ℝ) ^ d) / Real.log (n : ℝ) = d + Real.log C / Real.log (n : ℝ) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hnp : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hnp d).ne', Real.log_rpow hnp, add_div,
    mul_div_cancel_right₀ _ (Real.log_pos hn1).ne', add_comm]

private lemma limsup_log_div_log_nonneg (f : ℕ → ℕ) : (0 : EReal) ≤
    limsup (fun n : ℕ ↦ ((Real.log (f n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal)) atTop :=
  le_limsup_of_frequently_le (Eventually.of_forall fun _ ↦ EReal.coe_nonneg.mpr
    (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))).frequently
    (by isBoundedDefault)

private lemma limsup_log_div_log_le_of_growthLe {f g : ℕ → ℕ} (h : Group.GrowthLe f g) :
    limsup (fun n : ℕ ↦ ((Real.log (f n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal)) atTop ≤
      limsup (fun n : ℕ ↦ ((Real.log (g n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal)) atTop := by
  obtain ⟨C, hC, hfg⟩ := Group.growthLe_iff.mp h
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨r, hgr, hrf⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  obtain ⟨s, hgs, hsr⟩ := EReal.lt_iff_exists_real_btwn.mp hgr
  have hr_pos : 0 < r := EReal.coe_pos.mp ((limsup_log_div_log_nonneg g).trans_lt hgr)
  have htend : Tendsto (fun n : ℕ ↦ C * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ hn.trans (Nat.le_mul_of_pos_left n hC)⟩
  have hev_gc := (htend.eventually (eventually_lt_of_limsup_lt hgs (by isBoundedDefault))).mono
    fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
  have hconst := (tendsto_const_div_log_atTop ((1 + s) * Real.log (C : ℝ))).eventually
    (Iio_mem_nhds (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hsr)))
  refine not_le_of_gt hrf (limsup_le_of_le (by isBoundedDefault) ?_)
  filter_upwards [hev_gc, hconst, eventually_ge_atTop 2] with n hgn hcn hn2
  apply EReal.coe_le_coe
  by_cases hf0 : f n = 0
  · rw [hf0, Nat.cast_zero, Real.log_zero, zero_div]; linarith [hr_pos]
  · have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hCn1 : (1 : ℝ) < ((C * n : ℕ) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by omega : 1 < n) (Nat.le_mul_of_pos_left n hC))
    have hfn_le : f n ≤ C * g (C * n) := hfg n (by omega)
    have hgn_pos : (0 : ℝ) < (g (C * n) : ℝ) := Nat.cast_pos.mpr <| by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hfn_le
      exact hf0 (Nat.eq_zero_of_le_zero hfn_le)
    have hlog_fn : Real.log (f n : ℝ) ≤ Real.log (C : ℝ) + Real.log (g (C * n) : ℝ) :=
      (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hf0))
        (by exact_mod_cast hfn_le)).trans_eq (Real.log_mul hC_pos.ne' hgn_pos.ne')
    have hlog_gn : Real.log (g (C * n) : ℝ) ≤ s * (Real.log (C : ℝ) + Real.log (n : ℝ)) := by
      have h1 := ((div_lt_iff₀ (Real.log_pos hCn1)).mp hgn).le
      rwa [Nat.cast_mul, Real.log_mul hC_pos.ne' (zero_lt_one.trans hn1).ne'] at h1
    have hnum : Real.log (f n : ℝ) ≤ Real.log (C : ℝ) + s * (Real.log (C : ℝ) + Real.log (n : ℝ)) :=
      by linarith
    have hdiv : Real.log (f n : ℝ) / Real.log (n : ℝ) ≤
        s + ((1 + s) * Real.log (C : ℝ)) / Real.log (n : ℝ) :=
      (div_le_div_of_nonneg_right hnum hlogn.le).trans_eq (by field_simp [hlogn.ne']; ring)
    linarith

private lemma limsup_coe_le_of_eventually_le {f : ℕ → ℝ} {d : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n ≤ d + ε) :
    limsup (fun n ↦ ((f n : ℝ) : EReal)) atTop ≤ (d : EReal) := by
  refine le_of_not_gt fun hlt ↦ let ⟨r, hdr, hr_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt; ?_
  exact not_le_of_gt hr_lt <| limsup_le_of_le (by isBoundedDefault)
    ((h (r - d) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hdr))).mono fun _ hn ↦
      EReal.coe_le_coe (by linarith))

private lemma coe_le_limsup_of_frequently_ge {f : ℕ → ℝ} {d : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, d - ε ≤ f n) :
    (d : EReal) ≤ limsup (fun n ↦ ((f n : ℝ) : EReal)) atTop := by
  refine le_of_not_gt fun hlt ↦ let ⟨r, hr_lt, hrd⟩ := EReal.lt_iff_exists_real_btwn.mp hlt; ?_
  exact not_le_of_gt hr_lt <| le_limsup_of_frequently_le
    ((h (d - r) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hrd))).mono fun _ hn ↦
      EReal.coe_le_coe (by linarith)) (by isBoundedDefault)

private lemma not_one_mem_iSup_graded {k A ι : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    [Nontrivial A] [DecidableEq ι] [AddMonoid ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    {P : ι → Prop} (hP0 : ¬ P 0) (h1 : (1 : A) ∈ ⨆ (i : ι) (_ : P i), 𝒜 i) : False := by
  have hker : ⨆ (i : ι) (_ : P i), 𝒜 i ≤ LinearMap.ker (GradedAlgebra.proj 𝒜 0) :=
    iSup₂_le fun i hi _ hx ↦ by
      rw [LinearMap.mem_ker, GradedAlgebra.proj_apply]
      have hi0 : i ≠ 0 := fun h ↦ hP0 (h ▸ hi)
      simp [DirectSum.decompose_of_mem_ne 𝒜 hx hi0]
  have h1_one : GradedAlgebra.proj 𝒜 0 (1 : A) = 1 := by
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 (SetLike.one_mem_graded 𝒜)]
  exact one_ne_zero (h1_one.symm.trans (hker h1))

end Helpers

/-! ### Finite-dimensional unital generating subspaces -/

section GeneratingSubspaces

/-- Finite-dimensional unital generating subspace `V ≤ A`: finite-dimensional over `k`,
containing `1`, with `⨆ n : ℕ, V ^ n = ⊤`. -/
def IsFGGeneratingSubspace (k : Type*) {A : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    (V : Submodule k A) : Prop :=
  Module.Finite k V ∧ (1 : A) ∈ V ∧ ⨆ n : ℕ, (V ^ n : Submodule k A) = ⊤

/-- Definitional unfolding of `Algebra.IsFGGeneratingSubspace`. -/
theorem isFGGeneratingSubspace_def (k : Type*) {A : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    (V : Submodule k A) : IsFGGeneratingSubspace k V =
      (Module.Finite k V ∧ (1 : A) ∈ V ∧ ⨆ n : ℕ, (V ^ n : Submodule k A) = ⊤) := by rfl

@[simp, grind =] theorem isFGGeneratingSubspace_iff {k A : Type*} [Field k] [Ring A]
    [_root_.Algebra k A] {V : Submodule k A} : IsFGGeneratingSubspace k V ↔
      Module.Finite k V ∧ (1 : A) ∈ V ∧ ⨆ n : ℕ, (V ^ n : Submodule k A) = ⊤ := by rfl

section BasicGen
variable {k A : Type*} [Field k] [Ring A] [_root_.Algebra k A]

/-- A finite-dimensional unital generating subspace is finite-dimensional over `k`. -/
theorem IsFGGeneratingSubspace.finite {V : Submodule k A} (hV : IsFGGeneratingSubspace k V) :
    Module.Finite k V := hV.1

/-- A finite-dimensional unital generating subspace contains `1 : A`. -/
theorem IsFGGeneratingSubspace.one_mem {V : Submodule k A} (hV : IsFGGeneratingSubspace k V) :
    (1 : A) ∈ V := hV.2.1

/-- The powers of a finite-dimensional unital generating subspace exhaust `A`. -/
theorem IsFGGeneratingSubspace.iSup_pow_eq_top {V : Submodule k A}
    (hV : IsFGGeneratingSubspace k V) : ⨆ n : ℕ, (V ^ n : Submodule k A) = ⊤ := hV.2.2

/-- When `V` is a unital generating subspace, `n ↦ V ^ n` is monotone. -/
theorem IsFGGeneratingSubspace.mono_pow {V : Submodule k A} (hV : IsFGGeneratingSubspace k V)
    {m n : ℕ} (hmn : m ≤ n) : V ^ m ≤ V ^ n :=
  pow_le_pow_right' (Submodule.one_le.mpr hV.one_mem) hmn

/-- Every element of `A` lies in some power `V ^ n` of a generating subspace `V`. -/
theorem IsFGGeneratingSubspace.exists_mem_pow {V : Submodule k A}
    (hV : IsFGGeneratingSubspace k V) (a : A) : ∃ n : ℕ, a ∈ V ^ n := by
  have hmono : Monotone (fun n : ℕ ↦ (V ^ n : Submodule k A)) := fun _ _ hmn ↦ hV.mono_pow hmn
  exact (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp
    (by rw [hV.iSup_pow_eq_top]; exact Submodule.mem_top)

/-- Every finite-dimensional `k`-subspace `W ≤ A` is contained in some power `V ^ m`. -/
theorem IsFGGeneratingSubspace.exists_pow_le {V W : Submodule k A}
    (hV : IsFGGeneratingSubspace k V) (hW : Module.Finite k W) : ∃ m : ℕ, W ≤ V ^ m := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hW; choose idx hidx using hV.exists_mem_pow
  refine ⟨s.sup idx, ?_⟩; rw [← hs, Submodule.span_le]
  exact fun a ha ↦ hV.mono_pow (Finset.le_sup ha) (hidx a)

/-- Enlarging a generating subspace by any finite-dimensional subspace preserves the property. -/
theorem IsFGGeneratingSubspace.sup_left {V W : Submodule k A} (hV : IsFGGeneratingSubspace k V)
    (hW : Module.Finite k W) : IsFGGeneratingSubspace k (V ⊔ W) :=
  ⟨Module.Finite.of_fg ((Module.Finite.iff_fg.mp hV.finite).sup (Module.Finite.iff_fg.mp hW)),
    Submodule.mem_sup_left hV.one_mem,
    top_unique <| hV.iSup_pow_eq_top ▸ iSup_mono fun n ↦ pow_le_pow_left' (le_sup_left : V ≤ _) n⟩

/-- Every finitely generated `k`-algebra admits a finite-dimensional unital generating subspace. -/
theorem exists_isFGGeneratingSubspace_of_finiteType [hA : _root_.Algebra.FiniteType k A] :
    ∃ V : Submodule k A, IsFGGeneratingSubspace k V := by
  classical
  obtain ⟨s, hs⟩ := hA.out; let V : Submodule k A := Submodule.span k (insert (1 : A) (s : Set A))
  have h1 : (1 : A) ∈ V := Submodule.subset_span (Set.mem_insert 1 _)
  have hmono : Monotone (fun n : ℕ ↦ (V ^ n : Submodule k A)) :=
    fun _ _ hmn ↦ pow_le_pow_right' (Submodule.one_le.mpr h1) hmn
  let S : Subalgebra k A :=
    { carrier := (⨆ n : ℕ, (V ^ n : Submodule k A) : Submodule k A)
      mul_mem' := fun ha hb ↦ by
        obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp ha
        obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp hb
        exact Submodule.mem_iSup_of_mem (m + n) (by rw [pow_add]; exact Submodule.mul_mem_mul hm hn)
      one_mem' := Submodule.mem_iSup_of_mem 0 (Submodule.one_le.mp le_rfl)
      add_mem' := fun ha hb ↦ Submodule.add_mem _ ha hb, zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun r ↦ Submodule.mem_iSup_of_mem 0
        (by rw [pow_zero, Submodule.mem_one]; exact ⟨r, rfl⟩) }
  have hStop : S = ⊤ := top_unique <| hs ▸ _root_.Algebra.adjoin_le fun x hx ↦
    Submodule.mem_iSup_of_mem 1
      ((pow_one V).symm ▸ Submodule.subset_span (Set.mem_insert_of_mem 1 hx))
  exact ⟨V, Module.Finite.span_of_finite k (Set.Finite.insert 1 s.finite_toSet), h1,
    top_unique fun a _ ↦ by change a ∈ S; rw [hStop]; trivial⟩

/-- An algebra admitting a finite-dimensional unital generating subspace is of finite type. -/
theorem IsFGGeneratingSubspace.finiteType {V : Submodule k A} (hV : IsFGGeneratingSubspace k V) :
    _root_.Algebra.FiniteType k A := by
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hV.finite; refine ⟨⟨s, top_unique fun a _ ↦ ?_⟩⟩
  let S := _root_.Algebra.adjoin k (s : Set A)
  have hVle : V ≤ S.toSubmodule := hs ▸ Submodule.span_le.mpr _root_.Algebra.subset_adjoin
  have hpow : ∀ n : ℕ, (V ^ n : Submodule k A) ≤ S.toSubmodule := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, Submodule.one_le]; exact S.one_mem
    | succ n ih =>
      exact pow_succ V n ▸ Submodule.mul_le.mpr fun _ hx _ hy ↦ S.mul_mem (ih hx) (hVle hy)
  obtain ⟨n, hn⟩ := hV.exists_mem_pow a; exact hpow n hn

/-- `k`-algebra equivalences preserve `IsFGGeneratingSubspace`. -/
theorem IsFGGeneratingSubspace.map_equiv {B : Type*} [Ring B] [_root_.Algebra k B]
    (e : A ≃ₐ[k] B) {V : Submodule k A} (hV : IsFGGeneratingSubspace k V) :
    IsFGGeneratingSubspace k (V.map e.toLinearMap) := by
  refine ⟨Module.Finite.of_fg ((Module.Finite.iff_fg.mp hV.finite).map e.toLinearMap),
    ⟨1, hV.one_mem, map_one e⟩, top_unique fun b _ ↦ ?_⟩
  obtain ⟨n, hn⟩ := hV.exists_mem_pow (e.symm b)
  exact Submodule.mem_iSup_of_mem n (map_pow_equiv e V n ▸ ⟨e.symm b, hn, e.apply_symm_apply b⟩)

private lemma growthLe_finrank_of_le {V W : Submodule k A}
    (hV : IsFGGeneratingSubspace k V) (hW : Module.Finite k W) :
    Group.GrowthLe (fun n ↦ Module.finrank k ↑(W ^ n)) (fun n ↦ Module.finrank k ↑(V ^ n)) := by
  obtain ⟨m, hm⟩ := hV.exists_pow_le hW
  let C : ℕ := max m 1
  have hWC : W ≤ V ^ C := hm.trans (hV.mono_pow (le_max_left m 1))
  refine Group.growthLe_iff.mpr ⟨C, le_max_right m 1, fun n _ ↦ ?_⟩
  have hfin : Module.Finite k ↑(V ^ (C * n)) := finite_pow hV.finite (C * n)
  exact (Submodule.finrank_mono ((pow_le_pow_left' hWC n).trans_eq (pow_mul V C n).symm)).trans
    (Nat.le_mul_of_pos_left _ (le_max_right m 1))

/-- Any two finite-dimensional unital generating subspaces have growth-equivalent power
dimension sequences. -/
theorem IsFGGeneratingSubspace.growthEquiv_finrank {V W : Submodule k A}
    (hV : IsFGGeneratingSubspace k V) (hW : IsFGGeneratingSubspace k W) :
    Group.GrowthEquiv (fun n ↦ Module.finrank k ↑(V ^ n)) (fun n ↦ Module.finrank k ↑(W ^ n)) :=
  Group.growthEquiv_iff.mpr
    ⟨growthLe_finrank_of_le hW hV.finite, growthLe_finrank_of_le hV hW.finite⟩

/-- For any generating subspace `V`, `gkDim k A = subspacePowGrowth k V`. -/
theorem IsFGGeneratingSubspace.gkDim_eq_subspacePowGrowth {V : Submodule k A}
    (hV : IsFGGeneratingSubspace k V) : gkDim k A = subspacePowGrowth k V := by
  refine le_antisymm (gkDim_le_iff.mpr fun W hW _ ↦ ?_)
    (subspacePowGrowth_le_gkDim hV.finite hV.one_mem)
  rw [subspacePowGrowth_def, subspacePowGrowth_def]
  exact limsup_log_div_log_le_of_growthLe (growthLe_finrank_of_le hV hW)

end BasicGen
end GeneratingSubspaces

/-! ### Bavula return function and simplicity criteria -/

section ReturnFunction

/-- Two-sided return predicate: `1 ∈ V ^ r * span_k {a} * V ^ r`. -/
def OneMemTwoSidedSpan (k : Type*) {A : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    (V : Submodule k A) (r : ℕ) (a : A) : Prop :=
  (1 : A) ∈ V ^ r * Submodule.span k {a} * V ^ r

/-- Definitional unfolding of `Algebra.OneMemTwoSidedSpan`. -/
theorem oneMemTwoSidedSpan_def (k : Type*) {A : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    (V : Submodule k A) (r : ℕ) (a : A) :
    OneMemTwoSidedSpan k V r a = ((1 : A) ∈ V ^ r * Submodule.span k {a} * V ^ r) := by rfl

@[simp, grind =] theorem oneMemTwoSidedSpan_iff {k A : Type*} [Field k] [Ring A]
    [_root_.Algebra k A] {V : Submodule k A} {r : ℕ} {a : A} :
    OneMemTwoSidedSpan k V r a ↔ (1 : A) ∈ V ^ r * Submodule.span k {a} * V ^ r := by rfl

/-- Extended-natural Bavula return function in `ℕ∞`. -/
noncomputable def returnFunctionENat (k : Type*) {A : Type*} [Field k] [Ring A]
    [_root_.Algebra k A] (V : Submodule k A) (n : ℕ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : ∀ a ∈ V ^ n, a ≠ 0 → OneMemTwoSidedSpan k V r a), (r : ℕ∞)

/-- Definitional unfolding of `Algebra.returnFunctionENat`. -/
theorem returnFunctionENat_def (k : Type*) {A : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    (V : Submodule k A) (n : ℕ) : returnFunctionENat k V n =
      ⨅ (r : ℕ) (_ : ∀ a ∈ V ^ n, a ≠ 0 → OneMemTwoSidedSpan k V r a), (r : ℕ∞) := by rfl

/-- Predicate expressing that `returnFunctionENat k V n ≠ ⊤` for all `n : ℕ`. -/
def HasFiniteReturn (k : Type*) {A : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    (V : Submodule k A) : Prop :=
  ∀ n : ℕ, returnFunctionENat k V n ≠ ⊤

/-- Definitional unfolding of `Algebra.HasFiniteReturn`. -/
theorem hasFiniteReturn_def (k : Type*) {A : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    (V : Submodule k A) : HasFiniteReturn k V = (∀ n : ℕ, returnFunctionENat k V n ≠ ⊤) := by rfl

@[simp, grind =] theorem hasFiniteReturn_iff {k A : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    {V : Submodule k A} : HasFiniteReturn k V ↔ ∀ n : ℕ, returnFunctionENat k V n ≠ ⊤ := by rfl

/-- Natural-number truncation of `returnFunctionENat` (meaningful when `≠ ⊤`). -/
noncomputable def returnFunctionNat (k : Type*) {A : Type*} [Field k] [Ring A]
    [_root_.Algebra k A] (V : Submodule k A) (n : ℕ) : ℕ :=
  (returnFunctionENat k V n).toNat

/-- Definitional unfolding of `Algebra.returnFunctionNat`. -/
theorem returnFunctionNat_def (k : Type*) {A : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    (V : Submodule k A) (n : ℕ) : returnFunctionNat k V n = (returnFunctionENat k V n).toNat := by
  rfl

section ReturnLemmas
variable {k A : Type*} [Field k] [Ring A] [_root_.Algebra k A]

/-- Finite-sum characterization of `OneMemTwoSidedSpan k V r a`. -/
theorem oneMemTwoSidedSpan_iff_exists_sum {V : Submodule k A} {r : ℕ} {a : A} :
    OneMemTwoSidedSpan k V r a ↔ ∃ (m : ℕ) (x y : Fin m → A),
      (∀ i, x i ∈ V ^ r) ∧ (∀ i, y i ∈ V ^ r) ∧ ∑ i, x i * a * y i = 1 := by
  rw [oneMemTwoSidedSpan_iff]
  refine ⟨fun h1 ↦ ?_, fun ⟨_, _, _, hx, hy, hsum⟩ ↦ hsum ▸ Submodule.sum_mem _ fun i _ ↦
    Submodule.mul_mem_mul (Submodule.mul_mem_mul (hx i) (Submodule.subset_span rfl)) (hy i)⟩
  let S : Submodule k A :=
    { carrier := { z | ∃ (m : ℕ) (x y : Fin m → A),
        (∀ i, x i ∈ V ^ r) ∧ (∀ i, y i ∈ V ^ r) ∧ ∑ i, x i * a * y i = z }
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨m₁, x₁, y₁, hx₁, hy₁, rfl⟩ ⟨m₂, x₂, y₂, hx₂, hy₂, rfl⟩
        exact ⟨m₁ + m₂, Fin.append x₁ x₂, Fin.append y₁ y₂,
          Fin.addCases (fun j ↦ by simpa [Fin.append_left] using hx₁ j)
            (fun j ↦ by simpa [Fin.append_right] using hx₂ j),
          Fin.addCases (fun j ↦ by simpa [Fin.append_left] using hy₁ j)
            (fun j ↦ by simpa [Fin.append_right] using hy₂ j),
          by rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩
      smul_mem' := by
        rintro c _ ⟨m, x, y, hx, hy, rfl⟩
        exact ⟨m, fun i ↦ c • x i, y, fun i ↦ Submodule.smul_mem _ c (hx i), hy,
          by simp [Finset.smul_sum]⟩ }
  let L : Submodule k A :=
    { carrier := { u | ∀ y ∈ V ^ r, u * y ∈ S }
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun h₁ h₂ y hy ↦ by simpa [add_mul] using S.add_mem (h₁ y hy) (h₂ y hy)
      smul_mem' := fun c _ hu y hy ↦ by simpa [smul_mul_assoc] using S.smul_mem c (hu y hy) }
  have hL : V ^ r * Submodule.span k {a} ≤ L := Submodule.mul_le.mpr fun x hx b hb y hy ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
    exact ⟨1, fun _ ↦ c • x, fun _ ↦ y, fun _ ↦ Submodule.smul_mem _ c hx, fun _ ↦ hy, by simp⟩
  exact (Submodule.mul_le.mpr fun u hu y hy ↦ hL hu y hy) h1

/-- Monotonicity of `OneMemTwoSidedSpan` in the exponent `r` when `1 ∈ V`. -/
theorem oneMemTwoSidedSpan_mono_pow {V : Submodule k A} (h1 : (1 : A) ∈ V) {r s : ℕ} (hrs : r ≤ s)
    {a : A} (h : OneMemTwoSidedSpan k V r a) : OneMemTwoSidedSpan k V s a :=
  have hp : V ^ r ≤ V ^ s := pow_le_pow_right' (Submodule.one_le.mpr h1) hrs
  sub_mul_le_mul (sub_mul_le_mul hp le_rfl) hp h

/-- Monotonicity of `OneMemTwoSidedSpan` in the subspace `V`. -/
theorem oneMemTwoSidedSpan_mono {V W : Submodule k A} (hVW : V ≤ W) {r : ℕ} {a : A}
    (h : OneMemTwoSidedSpan k V r a) : OneMemTwoSidedSpan k W r a :=
  have hp : V ^ r ≤ W ^ r := pow_le_pow_left' hVW r
  sub_mul_le_mul (sub_mul_le_mul hp le_rfl) hp h

/-- Power rescaling: if `V ≤ W ^ c`, radius `r` in `V` yields radius `c * r` in `W`. -/
theorem oneMemTwoSidedSpan_of_le_pow {V W : Submodule k A} {c r : ℕ} (hVW : V ≤ W ^ c) {a : A}
    (h : OneMemTwoSidedSpan k V r a) : OneMemTwoSidedSpan k W (c * r) a :=
  have hp : V ^ r ≤ W ^ (c * r) := (pow_le_pow_left' hVW r).trans_eq (pow_mul W c r).symm
  sub_mul_le_mul (sub_mul_le_mul hp le_rfl) hp h

/-- `k`-algebra equivalences preserve `OneMemTwoSidedSpan`. -/
theorem oneMemTwoSidedSpan_map_equiv {B : Type*} [Ring B] [_root_.Algebra k B] (e : A ≃ₐ[k] B)
    (V : Submodule k A) (r : ℕ) (a : A) :
    OneMemTwoSidedSpan k (V.map e.toLinearMap) r (e a) ↔ OneMemTwoSidedSpan k V r a := by
  rw [oneMemTwoSidedSpan_iff_exists_sum, oneMemTwoSidedSpan_iff_exists_sum]
  refine ⟨fun ⟨m, x, y, hx, hy, hsum⟩ ↦ ⟨m, fun i ↦ e.symm (x i), fun i ↦ e.symm (y i),
      fun i ↦ let ⟨_, hu, heu⟩ := map_pow_equiv e V r ▸ hx i; by simpa [← heu] using hu,
      fun i ↦ let ⟨_, hv, hev⟩ := map_pow_equiv e V r ▸ hy i; by simpa [← hev] using hv,
      by simpa only [map_sum, map_mul, map_one, AlgEquiv.symm_apply_apply] using
        congrArg e.symm hsum⟩,
    fun ⟨m, x, y, hx, hy, hsum⟩ ↦ ⟨m, fun i ↦ e (x i), fun i ↦ e (y i),
      fun i ↦ map_pow_equiv e V r ▸ ⟨x i, hx i, rfl⟩,
      fun i ↦ map_pow_equiv e V r ▸ ⟨y i, hy i, rfl⟩,
      by simpa only [map_sum, map_mul, map_one] using congrArg e hsum⟩⟩

/-- In a nontrivial algebra, `0` never satisfies `OneMemTwoSidedSpan`. -/
theorem not_oneMemTwoSidedSpan_zero [Nontrivial A] (V : Submodule k A) (r : ℕ) :
    ¬ OneMemTwoSidedSpan k V r 0 := by
  rw [oneMemTwoSidedSpan_iff_exists_sum]; rintro ⟨_, _, _, -, -, hsum⟩
  simp only [mul_zero, zero_mul, Finset.sum_const_zero] at hsum; exact zero_ne_one hsum

/-- When `returnFunctionENat k V n ≠ ⊤`, coercing `returnFunctionNat` recovers it. -/
theorem coe_returnFunctionNat_of_ne_top {V : Submodule k A} {n : ℕ}
    (h : returnFunctionENat k V n ≠ ⊤) :
    (returnFunctionNat k V n : ℕ∞) = returnFunctionENat k V n := ENat.natCast_toNat h

/-- Under `HasFiniteReturn k V`, `returnFunctionNat k V n` coerces to `returnFunctionENat`. -/
theorem HasFiniteReturn.coe_returnFunctionNat {V : Submodule k A} (h : HasFiniteReturn k V)
    (n : ℕ) : (returnFunctionNat k V n : ℕ∞) = returnFunctionENat k V n :=
  coe_returnFunctionNat_of_ne_top (h n)

/-- Any uniform return radius `r` for `V ^ n` bounds `returnFunctionENat k V n` from above. -/
theorem returnFunctionENat_le_coe_of_forall {V : Submodule k A} {n r : ℕ}
    (h : ∀ a ∈ V ^ n, a ≠ 0 → OneMemTwoSidedSpan k V r a) :
    returnFunctionENat k V n ≤ (r : ℕ∞) := iInf₂_le r h

/-- `returnFunctionENat k V n ≠ ⊤` iff a finite uniform return radius `r : ℕ` exists. -/
theorem returnFunctionENat_ne_top_iff {V : Submodule k A} {n : ℕ} :
    returnFunctionENat k V n ≠ ⊤ ↔
      ∃ r : ℕ, ∀ a ∈ V ^ n, a ≠ 0 → OneMemTwoSidedSpan k V r a := by
  refine ⟨fun hne ↦ ?_, fun ⟨r, hr⟩ ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top r) (returnFunctionENat_le_coe_of_forall hr)⟩
  by_contra hnot; push Not at hnot; apply hne; rw [returnFunctionENat_def]
  exact top_unique (le_iInf fun r ↦ le_iInf fun hr ↦
    let ⟨a, haV, ha0, hno⟩ := hnot r; absurd (hr a haV ha0) hno)

/-- `returnFunctionENat k V n = ⊤` iff no finite uniform return radius exists for `V ^ n`. -/
theorem returnFunctionENat_eq_top_iff {V : Submodule k A} {n : ℕ} :
    returnFunctionENat k V n = ⊤ ↔
      ∀ r : ℕ, ∃ a ∈ V ^ n, a ≠ 0 ∧ ¬ OneMemTwoSidedSpan k V r a := by
  rw [← not_iff_not]; simpa only [not_forall, not_exists, not_and, not_not] using
    (returnFunctionENat_ne_top_iff (k := k) (V := V) (n := n))

/-- Whenever `returnFunctionENat k V n ≠ ⊤`, `returnFunctionNat k V n` is attained. -/
theorem forall_oneMemTwoSidedSpan_returnFunctionNat {V : Submodule k A} {n : ℕ}
    (hne : returnFunctionENat k V n ≠ ⊤) :
    ∀ a ∈ V ^ n, a ≠ 0 → OneMemTwoSidedSpan k V (returnFunctionNat k V n) a := by
  classical
  have hex := returnFunctionENat_ne_top_iff.mp hne
  have heq : returnFunctionENat k V n = (Nat.find hex : ℕ∞) := le_antisymm
    (returnFunctionENat_le_coe_of_forall (Nat.find_spec hex))
    (le_iInf fun _ ↦ le_iInf fun hr ↦ Nat.cast_le.mpr (Nat.find_min' hex hr))
  rw [returnFunctionNat_def, heq, ENat.toNat_natCast]; exact Nat.find_spec hex

/-- Exact characterization of `returnFunctionENat k V n ≤ r` when `1 ∈ V`. -/
theorem returnFunctionENat_le_coe_iff {V : Submodule k A} (h1 : (1 : A) ∈ V) {n r : ℕ} :
    returnFunctionENat k V n ≤ (r : ℕ∞) ↔
      ∀ a ∈ V ^ n, a ≠ 0 → OneMemTwoSidedSpan k V r a := by
  refine ⟨fun hle a ha ha0 ↦ ?_, returnFunctionENat_le_coe_of_forall⟩
  have hne : returnFunctionENat k V n ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hle
  have hnat : returnFunctionNat k V n ≤ r := by
    rw [← Nat.cast_le (α := ℕ∞), coe_returnFunctionNat_of_ne_top hne]; exact hle
  exact oneMemTwoSidedSpan_mono_pow h1 hnat
    (forall_oneMemTwoSidedSpan_returnFunctionNat hne a ha ha0)

/-- When `1 ∈ V`, the return function `n ↦ returnFunctionENat k V n` is monotone. -/
theorem returnFunctionENat_mono {V : Submodule k A} (h1 : (1 : A) ∈ V) {m n : ℕ} (hmn : m ≤ n) :
    returnFunctionENat k V m ≤ returnFunctionENat k V n := by
  have hpow : V ^ m ≤ V ^ n := pow_le_pow_right' (Submodule.one_le.mpr h1) hmn
  rw [returnFunctionENat_def, returnFunctionENat_def]
  exact le_iInf fun r ↦ le_iInf fun hr ↦ iInf₂_le r fun a ha ha0 ↦ hr a (hpow ha) ha0

/-- Under `1 ∈ V` and `HasFiniteReturn k V`, `returnFunctionNat k V` is monotone. -/
theorem returnFunctionNat_mono {V : Submodule k A} (h1 : (1 : A) ∈ V) (hfin : HasFiniteReturn k V)
    {m n : ℕ} (hmn : m ≤ n) : returnFunctionNat k V m ≤ returnFunctionNat k V n := by
  rw [← Nat.cast_le (α := ℕ∞), hfin.coe_returnFunctionNat m, hfin.coe_returnFunctionNat n]
  exact returnFunctionENat_mono h1 hmn

/-- `k`-algebra equivalences preserve `returnFunctionENat`. -/
theorem returnFunctionENat_map_equiv {B : Type*} [Ring B] [_root_.Algebra k B] (e : A ≃ₐ[k] B)
    (V : Submodule k A) (n : ℕ) :
    returnFunctionENat k (V.map e.toLinearMap) n = returnFunctionENat k V n := by
  rw [returnFunctionENat_def, returnFunctionENat_def]; congr 1; ext r
  have hiff : (∀ b ∈ (V.map e.toLinearMap) ^ n, b ≠ 0 →
      OneMemTwoSidedSpan k (V.map e.toLinearMap) r b) ↔
      (∀ a ∈ V ^ n, a ≠ 0 → OneMemTwoSidedSpan k V r a) := ⟨fun h a ha ha0 ↦
    (oneMemTwoSidedSpan_map_equiv e V r a).mp (h (e a) (map_pow_equiv e V n ▸ ⟨a, ha, rfl⟩)
      fun hz ↦ ha0 (e.injective (by simpa using hz))),
    fun h b hb hb0 ↦ let ⟨a, ha, he⟩ := map_pow_equiv e V n ▸ hb; he ▸
      (oneMemTwoSidedSpan_map_equiv e V r a).mpr (h a ha fun hz ↦ hb0 (by simp [← he, hz]))⟩
  simp only [hiff]

/-- `k`-algebra equivalences preserve `HasFiniteReturn`. -/
theorem hasFiniteReturn_map_equiv {B : Type*} [Ring B] [_root_.Algebra k B] (e : A ≃ₐ[k] B)
    (V : Submodule k A) : HasFiniteReturn k (V.map e.toLinearMap) ↔ HasFiniteReturn k V := by
  simp only [hasFiniteReturn_iff, returnFunctionENat_map_equiv]

/-- `k`-algebra equivalences preserve `returnFunctionNat`. -/
theorem returnFunctionNat_map_equiv {B : Type*} [Ring B] [_root_.Algebra k B] (e : A ≃ₐ[k] B)
    (V : Submodule k A) (n : ℕ) :
    returnFunctionNat k (V.map e.toLinearMap) n = returnFunctionNat k V n := by
  rw [returnFunctionNat_def, returnFunctionNat_def, returnFunctionENat_map_equiv]

/-- **Simplicity from finite return**: a nontrivial `k`-algebra admitting a generating subspace
with finite return function is a simple ring. -/
theorem isSimpleRing_of_hasFiniteReturn [Nontrivial A] {V : Submodule k A}
    (hV : IsFGGeneratingSubspace k V) (hfin : HasFiniteReturn k V) : IsSimpleRing A := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ or_iff_not_imp_left.mpr fun hI ↦ ?_
  obtain ⟨a, haI, ha0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
  obtain ⟨n, hn⟩ := hV.exists_mem_pow a
  obtain ⟨m, x, y, -, -, hsum⟩ := oneMemTwoSidedSpan_iff_exists_sum.mp
    (forall_oneMemTwoSidedSpan_returnFunctionNat (hfin n) a hn ha0)
  exact I.one_mem_iff.mp <| hsum ▸ by
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin m)) I.zero_mem fun i s hi hs ↦ ?_
    rw [Finset.sum_insert hi]
    exact I.add_mem (I.mul_mem_right _ (y i) (I.mul_mem_left (x i) _ haI)) hs

/-- Contrapositive: in a nontrivial non-simple algebra, every generating subspace satisfies
`returnFunctionENat k V n = ⊤` for some `n`. -/
theorem exists_returnFunctionENat_eq_top_of_not_isSimpleRing [Nontrivial A] (hns : ¬ IsSimpleRing A)
    {V : Submodule k A} (hV : IsFGGeneratingSubspace k V) :
    ∃ n : ℕ, returnFunctionENat k V n = ⊤ := by
  by_contra hnot; push Not at hnot; exact hns (isSimpleRing_of_hasFiniteReturn hV hnot)

/-- Quantitative return-function comparison under `V ≤ W ^ c` and `W ≤ V ^ d` (all `d : ℕ`). -/
theorem returnFunctionENat_le_mul_of_pow_le {V W : Submodule k A} {c d : ℕ}
    (hVW : V ≤ W ^ c) (hWV : W ≤ V ^ d) (n : ℕ) :
    returnFunctionENat k V n ≤ (d : ℕ∞) * returnFunctionENat k W (c * n) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp only [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero]
    rw [pow_zero] at hWV
    have hVn1 : V ^ n ≤ (1 : Submodule k A) := (pow_le_pow_left'
      (hVW.trans ((pow_le_pow_left' hWV c).trans_eq (one_pow c))) n).trans_eq (one_pow n)
    refine le_antisymm (returnFunctionENat_le_coe_of_forall fun a ha ha0 ↦ ?_) zero_le
    obtain ⟨s, hs⟩ := Submodule.mem_one.mp (hVn1 ha)
    have hs0 : s ≠ 0 := by rintro rfl; exact ha0 (by simpa using hs.symm)
    exact oneMemTwoSidedSpan_iff_exists_sum.mpr ⟨1, fun _ ↦ algebraMap k A s⁻¹, fun _ ↦ 1,
      fun _ ↦ by rw [pow_zero, Submodule.mem_one]; exact ⟨s⁻¹, rfl⟩,
      fun _ ↦ by rw [pow_zero, Submodule.mem_one]; exact ⟨1, map_one _⟩, by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one, ← hs,
          ← map_mul, inv_mul_cancel₀ hs0, map_one]⟩
  · by_cases htop : returnFunctionENat k W (c * n) = ⊤
    · rw [htop, ENat.mul_top (by exact_mod_cast hd0)]; exact le_top
    · rw [← coe_returnFunctionNat_of_ne_top htop, ← Nat.cast_mul]
      exact returnFunctionENat_le_coe_of_forall fun a ha ha0 ↦ oneMemTwoSidedSpan_of_le_pow hWV
        (forall_oneMemTwoSidedSpan_returnFunctionNat htop a
          (((pow_le_pow_left' hVW n).trans_eq (pow_mul W c n).symm) ha) ha0)

/-- Quantitative `ℕ`-valued return-function comparison when `returnFunctionENat k W (c * n) ≠ ⊤`. -/
theorem returnFunctionNat_le_mul_of_pow_le {V W : Submodule k A} {c d : ℕ}
    (hVW : V ≤ W ^ c) (hWV : W ≤ V ^ d) {n : ℕ} (hne : returnFunctionENat k W (c * n) ≠ ⊤) :
    returnFunctionNat k V n ≤ d * returnFunctionNat k W (c * n) := by
  have hle := returnFunctionENat_le_mul_of_pow_le hVW hWV n
  rw [← coe_returnFunctionNat_of_ne_top hne, ← Nat.cast_mul] at hle
  rw [← Nat.cast_le (α := ℕ∞),
    coe_returnFunctionNat_of_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)]
  exact hle

/-- `HasFiniteReturn` is invariant across finite-dimensional unital generating subspaces. -/
theorem hasFiniteReturn_iff_of_isFGGeneratingSubspace {V W : Submodule k A}
    (hV : IsFGGeneratingSubspace k V) (hW : IsFGGeneratingSubspace k W) :
    HasFiniteReturn k V ↔ HasFiniteReturn k W := by
  have hdir : ∀ {U₁ U₂ : Submodule k A}, IsFGGeneratingSubspace k U₁ →
      IsFGGeneratingSubspace k U₂ → HasFiniteReturn k U₂ → HasFiniteReturn k U₁ :=
    fun h₁ h₂ hfin n ↦ by
      obtain ⟨c, hc⟩ := h₂.exists_pow_le h₁.finite; obtain ⟨d, hd⟩ := h₁.exists_pow_le h₂.finite
      have hle := returnFunctionENat_le_mul_of_pow_le hc hd n
      rw [← hfin.coe_returnFunctionNat (c * n), ← Nat.cast_mul] at hle
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  exact ⟨hdir hW hV, hdir hV hW⟩

/-- Return-function growth dominance `returnFunctionNat k V ≼ returnFunctionNat k W`. -/
theorem growthLe_returnFunctionNat_of_isFGGeneratingSubspace {V W : Submodule k A}
    (hV : IsFGGeneratingSubspace k V) (hW : IsFGGeneratingSubspace k W)
    (hfin : HasFiniteReturn k W) :
    Group.GrowthLe (returnFunctionNat k V) (returnFunctionNat k W) := by
  obtain ⟨c, hc⟩ := hW.exists_pow_le hV.finite; obtain ⟨d, hd⟩ := hV.exists_pow_le hW.finite
  let C : ℕ := max (max c d) 1
  exact Group.growthLe_iff.mpr ⟨C, le_max_right _ 1, fun n _ ↦ returnFunctionNat_le_mul_of_pow_le
    (hc.trans (hW.mono_pow ((le_max_left c d).trans (le_max_left _ 1))))
    (hd.trans (hV.mono_pow ((le_max_right c d).trans (le_max_left _ 1)))) (hfin (C * n))⟩

/-- **Generator invariance of return growth**: any two generating subspaces with finite return
have growth-equivalent `ℕ`-valued return functions. -/
theorem growthEquiv_returnFunctionNat_of_isFGGeneratingSubspace {V W : Submodule k A}
    (hV : IsFGGeneratingSubspace k V) (hW : IsFGGeneratingSubspace k W)
    (hfin : HasFiniteReturn k V) :
    Group.GrowthEquiv (returnFunctionNat k V) (returnFunctionNat k W) :=
  Group.growthEquiv_iff.mpr
    ⟨growthLe_returnFunctionNat_of_isFGGeneratingSubspace hV hW
        ((hasFiniteReturn_iff_of_isFGGeneratingSubspace hV hW).mp hfin),
      growthLe_returnFunctionNat_of_isFGGeneratingSubspace hW hV hfin⟩

end ReturnLemmas
end ReturnFunction

/-! ### Filter dimension (`EReal`) and guarded real `limsup` -/

section FilterDimension

/-- Return-function growth exponent of `V ≤ A` in `EReal` (`⊤` when `¬ HasFiniteReturn k V`). -/
noncomputable def subspaceReturnGrowth (k : Type*) {A : Type*} [Field k] [Ring A]
    [_root_.Algebra k A] (V : Submodule k A) : EReal :=
  @ite EReal (HasFiniteReturn k V) (Classical.propDecidable _)
    (limsup (fun n : ℕ ↦ ((Real.log (returnFunctionNat k V n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal))
      atTop) ⊤

/-- Definitional unfolding of `Algebra.subspaceReturnGrowth`. -/
theorem subspaceReturnGrowth_def (k : Type*) {A : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    (V : Submodule k A) : subspaceReturnGrowth k V =
      @ite EReal (HasFiniteReturn k V) (Classical.propDecidable _)
        (limsup (fun n : ℕ ↦ ((Real.log (returnFunctionNat k V n : ℝ) /
          Real.log (n : ℝ) : ℝ) : EReal)) atTop) ⊤ := by rfl

/-- Filter dimension of `A`: supremum of `subspaceReturnGrowth k V` over generating subspaces. -/
noncomputable def filterDim (k A : Type*) [Field k] [Ring A] [_root_.Algebra k A] : EReal :=
  ⨆ (V : Submodule k A) (_ : IsFGGeneratingSubspace k V), subspaceReturnGrowth k V

/-- Definitional unfolding of `Algebra.filterDim`. -/
theorem filterDim_def (k A : Type*) [Field k] [Ring A] [_root_.Algebra k A] : filterDim k A =
    ⨆ (V : Submodule k A) (_ : IsFGGeneratingSubspace k V), subspaceReturnGrowth k V := by rfl

section FilterDimAPI
variable {k A : Type*} [Field k] [Ring A] [_root_.Algebra k A]

/-- Explicit `limsup` formula for `subspaceReturnGrowth k V` under `HasFiniteReturn k V`. -/
theorem subspaceReturnGrowth_of_hasFiniteReturn {V : Submodule k A} (hfin : HasFiniteReturn k V) :
    subspaceReturnGrowth k V = limsup (fun n : ℕ ↦
      ((Real.log (returnFunctionNat k V n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal)) atTop := by
  simp only [subspaceReturnGrowth_def, hfin, ↓reduceIte]

/-- When `¬ HasFiniteReturn k V`, `subspaceReturnGrowth k V = ⊤`. -/
theorem subspaceReturnGrowth_of_not_hasFiniteReturn {V : Submodule k A}
    (hnot : ¬ HasFiniteReturn k V) : subspaceReturnGrowth k V = ⊤ := by
  simp only [subspaceReturnGrowth_def, hnot, ↓reduceIte]

/-- `k`-algebra equivalences preserve `subspaceReturnGrowth`. -/
theorem subspaceReturnGrowth_map_equiv {B : Type*} [Ring B] [_root_.Algebra k B]
    (e : A ≃ₐ[k] B) (V : Submodule k A) :
    subspaceReturnGrowth k (V.map e.toLinearMap) = subspaceReturnGrowth k V := by
  by_cases hfin : HasFiniteReturn k V
  · rw [subspaceReturnGrowth_of_hasFiniteReturn ((hasFiniteReturn_map_equiv e V).mpr hfin),
      subspaceReturnGrowth_of_hasFiniteReturn hfin]
    congr 1; ext n; rw [returnFunctionNat_map_equiv]
  · rw [subspaceReturnGrowth_of_not_hasFiniteReturn
        (fun h ↦ hfin ((hasFiniteReturn_map_equiv e V).mp h)),
      subspaceReturnGrowth_of_not_hasFiniteReturn hfin]

/-- **Generator invariance of `subspaceReturnGrowth`**: any two generating subspaces agree. -/
theorem subspaceReturnGrowth_eq_of_isFGGeneratingSubspace {V W : Submodule k A}
    (hV : IsFGGeneratingSubspace k V) (hW : IsFGGeneratingSubspace k W) :
    subspaceReturnGrowth k V = subspaceReturnGrowth k W := by
  by_cases hfin : HasFiniteReturn k V
  · rw [subspaceReturnGrowth_of_hasFiniteReturn hfin, subspaceReturnGrowth_of_hasFiniteReturn
      ((hasFiniteReturn_iff_of_isFGGeneratingSubspace hV hW).mp hfin)]
    obtain ⟨hVW, hWV⟩ := Group.growthEquiv_iff.mp
      (growthEquiv_returnFunctionNat_of_isFGGeneratingSubspace hV hW hfin)
    exact le_antisymm (limsup_log_div_log_le_of_growthLe hVW)
      (limsup_log_div_log_le_of_growthLe hWV)
  · rw [subspaceReturnGrowth_of_not_hasFiniteReturn hfin,
      subspaceReturnGrowth_of_not_hasFiniteReturn
        (fun h ↦ hfin ((hasFiniteReturn_iff_of_isFGGeneratingSubspace hV hW).mpr h))]

/-- For any generating subspace `V`, `filterDim k A = subspaceReturnGrowth k V`. -/
theorem filterDim_eq_subspaceReturnGrowth {V : Submodule k A} (hV : IsFGGeneratingSubspace k V) :
    filterDim k A = subspaceReturnGrowth k V := by
  rw [filterDim_def]
  exact le_antisymm
    (iSup₂_le fun W hW ↦ (subspaceReturnGrowth_eq_of_isFGGeneratingSubspace hW hV).le)
    (le_iSup₂_of_le V hV le_rfl)

private lemma filterDim_le_of_equiv {B : Type*} [Ring B] [_root_.Algebra k B] (e : A ≃ₐ[k] B) :
    filterDim k A ≤ filterDim k B := by
  rw [filterDim_def, filterDim_def]
  exact iSup₂_le fun V hV ↦ subspaceReturnGrowth_map_equiv e V ▸
    le_iSup₂_of_le (V.map e.toLinearMap) (hV.map_equiv e) le_rfl

/-- `k`-algebra equivalences preserve `filterDim`. -/
theorem filterDim_congr {B : Type*} [Ring B] [_root_.Algebra k B] (e : A ≃ₐ[k] B) :
    filterDim k A = filterDim k B :=
  le_antisymm (filterDim_le_of_equiv e) (filterDim_le_of_equiv e.symm)

/-- If a generating subspace fails `HasFiniteReturn`, then `filterDim k A = ⊤`. -/
theorem filterDim_eq_top_of_not_hasFiniteReturn {V : Submodule k A}
    (hV : IsFGGeneratingSubspace k V) (hnot : ¬ HasFiniteReturn k V) : filterDim k A = ⊤ := by
  rw [filterDim_eq_subspaceReturnGrowth hV, subspaceReturnGrowth_of_not_hasFiniteReturn hnot]

/-- Every nontrivial finitely generated non-simple `k`-algebra has `filterDim k A = ⊤`. -/
theorem filterDim_eq_top_of_not_isSimpleRing [Nontrivial A] [_root_.Algebra.FiniteType k A]
    (hns : ¬ IsSimpleRing A) : filterDim k A = ⊤ := by
  obtain ⟨V, hV⟩ := exists_isFGGeneratingSubspace_of_finiteType (k := k) (A := A)
  exact filterDim_eq_top_of_not_hasFiniteReturn hV
    fun hfin ↦ hns (isSimpleRing_of_hasFiniteReturn hV hfin)

/-- Polynomial upper bound under `HasFiniteReturn` forces `subspaceReturnGrowth k V ≤ d`. -/
theorem subspaceReturnGrowth_le_of_bound {V : Submodule k A} (hfin : HasFiniteReturn k V)
    {C d : ℝ} (hC : 0 < C) (hd : 0 ≤ d)
    (hbound : ∀ᶠ n : ℕ in atTop, (returnFunctionNat k V n : ℝ) ≤ C * (n : ℝ) ^ d) :
    subspaceReturnGrowth k V ≤ (d : EReal) := by
  rw [subspaceReturnGrowth_of_hasFiniteReturn hfin]
  refine limsup_coe_le_of_eventually_le fun ε hε ↦ ?_
  have hdiv := (tendsto_const_div_log_atTop (Real.log C)).eventually (Iio_mem_nhds hε)
  filter_upwards [hbound, hdiv, eventually_ge_atTop 2] with n hbn hdn hn2
  by_cases hr0 : returnFunctionNat k V n = 0
  · rw [hr0, Nat.cast_zero, Real.log_zero, zero_div]; linarith
  · have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hle : Real.log (returnFunctionNat k V n : ℝ) / Real.log (n : ℝ) ≤
        d + Real.log C / Real.log (n : ℝ) :=
      (div_le_div_of_nonneg_right (Real.log_le_log
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)) hbn) hlogn.le).trans_eq
        (log_mul_rpow_div_log hC hn2)
    linarith

/-- Frequent polynomial lower bound forces `(d : EReal) ≤ subspaceReturnGrowth k V`
(unconditional, even without `HasFiniteReturn`). -/
theorem le_subspaceReturnGrowth_of_frequently_bound {V : Submodule k A} {C d : ℝ} (hC : 0 < C)
    (hbound : ∃ᶠ n : ℕ in atTop, C * (n : ℝ) ^ d ≤ (returnFunctionNat k V n : ℝ)) :
    (d : EReal) ≤ subspaceReturnGrowth k V := by
  by_cases hfin : HasFiniteReturn k V
  · rw [subspaceReturnGrowth_of_hasFiniteReturn hfin]
    refine coe_le_limsup_of_frequently_ge fun ε hε ↦ ?_
    have hdiv := (tendsto_const_div_log_atTop (Real.log C)).eventually
      (Ioi_mem_nhds (neg_lt_zero.mpr hε))
    refine (hbound.and_eventually (hdiv.and (eventually_ge_atTop 2))).mono ?_
    rintro n ⟨hbn, hdn, hn2⟩
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hge : d + Real.log C / Real.log (n : ℝ) ≤
        Real.log (returnFunctionNat k V n : ℝ) / Real.log (n : ℝ) :=
      (log_mul_rpow_div_log hC hn2).symm.trans_le (div_le_div_of_nonneg_right
        (Real.log_le_log (mul_pos hC (Real.rpow_pos_of_pos (zero_lt_one.trans hn1) d)) hbn)
        (Real.log_pos hn1).le)
    linarith
  · rw [subspaceReturnGrowth_of_not_hasFiniteReturn hfin]; exact le_top

/-- Under `HasFiniteReturn` and `subspaceReturnGrowth k V < ⊤`, the log-ratio is bounded above. -/
theorem isBoundedUnder_log_returnFunctionNat {V : Submodule k A} (hfin : HasFiniteReturn k V)
    (hlt : subspaceReturnGrowth k V < ⊤) : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ Real.log (returnFunctionNat k V n : ℝ) / Real.log (n : ℝ)) := by
  rw [subspaceReturnGrowth_of_hasFiniteReturn hfin] at hlt
  obtain ⟨M, hM, -⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  exact ⟨M, (eventually_lt_of_limsup_lt hM (by isBoundedDefault)).mono
    fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le⟩

/-- The real log-ratio sequence is always cobounded below by `0`. -/
theorem isCoboundedUnder_log_returnFunctionNat (V : Submodule k A) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ Real.log (returnFunctionNat k V n : ℝ) / Real.log (n : ℝ)) :=
  isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))

/-- Guarded real `limsup` equality: when `HasFiniteReturn k V` and `subspaceReturnGrowth k V < ⊤`,
the `ℝ`-valued `limsup` equals `(subspaceReturnGrowth k V).toReal`. -/
theorem limsup_log_returnFunctionNat_eq_toReal {V : Submodule k A} (hfin : HasFiniteReturn k V)
    (hlt : subspaceReturnGrowth k V < ⊤) :
    limsup (fun n : ℕ ↦ Real.log (returnFunctionNat k V n : ℝ) / Real.log (n : ℝ)) atTop =
      (subspaceReturnGrowth k V).toReal := by
  set f : ℕ → ℝ := fun n ↦ Real.log (returnFunctionNat k V n : ℝ) / Real.log (n : ℝ)
  set r : ℝ := (subspaceReturnGrowth k V).toReal
  have hnonneg : (0 : EReal) ≤ subspaceReturnGrowth k V := by
    rw [subspaceReturnGrowth_of_hasFiniteReturn hfin]; exact limsup_log_div_log_nonneg _
  have hlim_eq : limsup (fun n ↦ ((f n : ℝ) : EReal)) atTop = (r : EReal) := by
    rw [← subspaceReturnGrowth_of_hasFiniteReturn hfin,
      EReal.coe_toReal hlt.ne (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hnonneg))]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · exact limsup_le_of_le (isCoboundedUnder_log_returnFunctionNat V)
      ((eventually_lt_of_limsup_lt (b := ((r + ε : ℝ) : EReal))
        (by rw [hlim_eq]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
        (by isBoundedDefault)).mono fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le)
  · have hlt' : ((r - ε : ℝ) : EReal) < limsup (fun n ↦ ((f n : ℝ) : EReal)) atTop := by
      rw [hlim_eq]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    linarith [le_limsup_of_frequently_le
      ((frequently_lt_of_lt_limsup (by isBoundedDefault) hlt').mono
        fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le)
      (isBoundedUnder_log_returnFunctionNat hfin hlt)]

/-- Coercion form of `limsup_log_returnFunctionNat_eq_toReal`. -/
theorem coe_limsup_log_returnFunctionNat_eq {V : Submodule k A} (hfin : HasFiniteReturn k V)
    (hlt : subspaceReturnGrowth k V < ⊤) :
    ((limsup (fun n : ℕ ↦ Real.log (returnFunctionNat k V n : ℝ) / Real.log (n : ℝ))
        atTop : ℝ) : EReal) = subspaceReturnGrowth k V := by
  have hnonneg : (0 : EReal) ≤ subspaceReturnGrowth k V := by
    rw [subspaceReturnGrowth_of_hasFiniteReturn hfin]; exact limsup_log_div_log_nonneg _
  rw [limsup_log_returnFunctionNat_eq_toReal hfin hlt]
  exact EReal.coe_toReal hlt.ne (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hnonneg))

end FilterDimAPI

/-- `subspaceReturnGrowth k V` is always nonnegative in `EReal`. -/
theorem subspaceReturnGrowth_nonneg (k : Type*) {A : Type*} [Field k] [Ring A]
    [_root_.Algebra k A] (V : Submodule k A) : 0 ≤ subspaceReturnGrowth k V := by
  by_cases hfin : HasFiniteReturn k V
  · rw [subspaceReturnGrowth_of_hasFiniteReturn hfin]
    exact limsup_log_div_log_nonneg (returnFunctionNat k V)
  · rw [subspaceReturnGrowth_of_not_hasFiniteReturn hfin]; exact le_top

/-- Every finitely generated `k`-algebra has nonnegative filter dimension. -/
theorem filterDim_nonneg (k A : Type*) [Field k] [Ring A] [_root_.Algebra k A]
    [_root_.Algebra.FiniteType k A] : 0 ≤ filterDim k A := by
  obtain ⟨V, hV⟩ := exists_isFGGeneratingSubspace_of_finiteType (k := k) (A := A)
  rw [filterDim_eq_subspaceReturnGrowth hV]; exact subspaceReturnGrowth_nonneg k V

end FilterDimension

/-! ### Graded degree lower bounds -/

section GradedLowerBound
variable {k A : Type*} [Field k] [Ring A] [_root_.Algebra k A]

/-- Every finite-dimensional `k`-subspace `V` of a `ℤ`-graded `k`-algebra is supported in
bounded degree `[-M, M]` for some `M ≥ 1`. -/
theorem exists_le_iSup_graded_natAbs_le (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
    {V : Submodule k A} (hV : Module.Finite k V) :
    ∃ M : ℕ, 1 ≤ M ∧ V ≤ ⨆ (i : ℤ) (_ : i.natAbs ≤ M), 𝒜 i := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hV
  let M : ℕ := max 1 (s.sup fun x ↦ (DirectSum.decompose 𝒜 x).support.sup Int.natAbs)
  refine ⟨M, le_max_left 1 _, ?_⟩
  rw [← hs, Submodule.span_le]; intro x hx
  rw [(DirectSum.sum_support_decompose 𝒜 x).symm]
  refine Submodule.sum_mem _ fun i hi ↦ Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem ?_
    (DirectSum.decompose 𝒜 x i).2)
  exact ((Finset.le_sup (f := Int.natAbs) hi).trans
    (Finset.le_sup (f := fun y ↦ (DirectSum.decompose 𝒜 y).support.sup Int.natAbs) hx)).trans
      (le_max_right 1 _)

/-- Powers of a subspace supported in `[-M, M]` are supported in `[-r * M, r * M]`. -/
theorem pow_le_iSup_graded_natAbs_le (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
    {V : Submodule k A} {M : ℕ} (hVM : V ≤ ⨆ (i : ℤ) (_ : i.natAbs ≤ M), 𝒜 i) (r : ℕ) :
    V ^ r ≤ ⨆ (i : ℤ) (_ : i.natAbs ≤ r * M), 𝒜 i := by
  induction r with
  | zero =>
    rw [pow_zero, Nat.zero_mul, Submodule.one_le]
    exact Submodule.mem_iSup_of_mem 0
      (Submodule.mem_iSup_of_mem (by simp) (SetLike.one_mem_graded 𝒜))
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]; refine (sub_mul_le_mul ih hVM).trans ?_
    simp_rw [Submodule.iSup_mul, Submodule.mul_iSup]
    exact iSup₂_le fun i hi ↦ iSup₂_le fun j hj ↦ Submodule.mul_le.mpr fun _ hx _ hy ↦
      Submodule.mem_iSup_of_mem (i + j) (Submodule.mem_iSup_of_mem
        ((Int.natAbs_add_le i j).trans (Nat.add_le_add hi hj)) (SetLike.mul_mem_graded hx hy))

/-- **Graded degree lower bound**: if `A` is nontrivial and `ℤ`-graded, `V` is supported in
`[-M, M]`, `a ∈ 𝒜 d`, and `1 ∈ V ^ r * span_k {a} * V ^ r`, then `|d| ≤ 2 * r * M`. -/
theorem natAbs_le_two_mul_of_oneMemTwoSidedSpan [Nontrivial A] (𝒜 : ℤ → Submodule k A)
    [GradedAlgebra 𝒜] {V : Submodule k A} {M r : ℕ} {d : ℤ} {a : A}
    (hVM : V ≤ ⨆ (i : ℤ) (_ : i.natAbs ≤ M), 𝒜 i) (ha : a ∈ 𝒜 d)
    (hret : OneMemTwoSidedSpan k V r a) : d.natAbs ≤ 2 * r * M := by
  have hVr := pow_le_iSup_graded_natAbs_le 𝒜 hVM r
  have htwo : V ^ r * Submodule.span k {a} * V ^ r ≤
      ⨆ (i : ℤ) (_ : (i - d).natAbs ≤ 2 * r * M), 𝒜 i := by
    refine (sub_mul_le_mul (sub_mul_le_mul hVr
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha))) hVr).trans ?_
    simp_rw [Submodule.iSup_mul, Submodule.mul_iSup]
    refine iSup₂_le fun i hi ↦ iSup₂_le fun j hj ↦ Submodule.mul_le.mpr fun _ hu _ hy ↦ ?_
    have hdeg : (i + d + j - d).natAbs ≤ 2 * r * M := by
      rw [show i + d + j - d = i + j by ring]; linarith [Int.natAbs_add_le i j]
    exact Submodule.mem_iSup_of_mem (i + d + j) (Submodule.mem_iSup_of_mem hdeg
      (SetLike.mul_mem_graded ((Submodule.mul_le.mpr fun _ hx _ hb ↦
        SetLike.mul_mem_graded hx hb) hu) hy))
  by_contra hlt; push Not at hlt
  exact not_one_mem_iSup_graded 𝒜
    (by simp only [zero_sub, Int.natAbs_neg]; omega) (htwo (oneMemTwoSidedSpan_iff.mp hret))

/-- General graded lower bound: frequent linear-degree homogeneous elements in `V ^ n` force
`1 ≤ filterDim k A`. -/
theorem one_le_filterDim_of_frequently_homogeneous_mem_pow [Nontrivial A]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] {V : Submodule k A} (hV : IsFGGeneratingSubspace k V)
    (hfreq : ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      ∃ d : ℤ, c * (n : ℝ) ≤ (d.natAbs : ℝ) ∧ ∃ a ∈ V ^ n, a ∈ 𝒜 d ∧ a ≠ 0) :
    (1 : EReal) ≤ filterDim k A := by
  rw [filterDim_eq_subspaceReturnGrowth hV]
  by_cases hfin : HasFiniteReturn k V
  · obtain ⟨c, hc, hfr⟩ := hfreq
    obtain ⟨M, hM1, hVM⟩ := exists_le_iSup_graded_natAbs_le 𝒜 hV.finite
    have hM_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
    have hbound : ∃ᶠ n : ℕ in atTop,
        (c / (2 * (M : ℝ))) * (n : ℝ) ^ (1 : ℝ) ≤ (returnFunctionNat k V n : ℝ) :=
      hfr.mono fun n ⟨d, hd, a, haV, haA, ha0⟩ ↦ by
        have hreal : (d.natAbs : ℝ) ≤ (2 * returnFunctionNat k V n * M : ℕ) := by
          exact_mod_cast natAbs_le_two_mul_of_oneMemTwoSidedSpan 𝒜 hVM haA
            (forall_oneMemTwoSidedSpan_returnFunctionNat (hfin n) a haV ha0)
        push_cast at hreal; rw [Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ hM_pos]; linarith
    simpa only [EReal.coe_one] using
      le_subspaceReturnGrowth_of_frequently_bound (div_pos hc hM_pos) hbound
  · rw [subspaceReturnGrowth_of_not_hasFiniteReturn hfin]; exact le_top

/-- In a nontrivial finitely generated `ℤ`-graded `k`-algebra, a non-nilpotent homogeneous element
of nonzero degree forces `1 ≤ filterDim k A`. -/
theorem one_le_filterDim_of_exists_not_isNilpotent_homogeneous [Nontrivial A]
    [_root_.Algebra.FiniteType k A] (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
    (h : ∃ d : ℤ, d ≠ 0 ∧ ∃ x ∈ 𝒜 d, ∀ m : ℕ, x ^ m ≠ 0) : (1 : EReal) ≤ filterDim k A := by
  obtain ⟨d, hd0, x, hx, hpow⟩ := h
  obtain ⟨V, hV⟩ := exists_isFGGeneratingSubspace_of_finiteType (k := k) (A := A)
  let W : Submodule k A := V ⊔ Submodule.span k {x}
  refine one_le_filterDim_of_frequently_homogeneous_mem_pow 𝒜
    (hV.sup_left (Module.Finite.span_of_finite k (Set.finite_singleton x)))
    ⟨1, zero_lt_one, (Eventually.of_forall fun n : ℕ ↦ ⟨n • d, ?_, x ^ n,
      Submodule.pow_mem_pow W (Submodule.mem_sup_right (Submodule.subset_span rfl)) n,
      SetLike.pow_mem_graded n hx, hpow n⟩).frequently⟩
  rw [one_mul]; exact_mod_cast (by
    rw [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right n (Int.natAbs_pos.mpr hd0) : n ≤ (n • d).natAbs)

/-- In a nontrivial finitely generated `ℕ`-graded `k`-algebra, any nonzero homogeneous element of
strictly positive degree forces `filterDim k A = ⊤`. -/
theorem filterDim_eq_top_of_natGraded_exists_ne_zero [Nontrivial A] [_root_.Algebra.FiniteType k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (h : ∃ d : ℕ, 0 < d ∧ ∃ x ∈ 𝒜 d, x ≠ 0) : filterDim k A = ⊤ := by
  obtain ⟨d, hd, x, hx, hx0⟩ := h
  obtain ⟨V, hV⟩ := exists_isFGGeneratingSubspace_of_finiteType (k := k) (A := A)
  obtain ⟨n, hn⟩ := hV.exists_mem_pow x
  refine filterDim_eq_top_of_not_hasFiniteReturn hV fun hfin ↦ ?_
  have hret := forall_oneMemTwoSidedSpan_returnFunctionNat (hfin n) x hn hx0
  have htop : ∀ r : ℕ, (V ^ r : Submodule k A) ≤ ⨆ i : ℕ, 𝒜 i := fun _ y _ ↦ by
    classical
    rw [(DirectSum.sum_support_decompose 𝒜 y).symm]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i (DirectSum.decompose 𝒜 y i).2
  have hpos : V ^ returnFunctionNat k V n * Submodule.span k {x} * V ^ returnFunctionNat k V n ≤
      ⨆ (i : ℕ) (_ : d ≤ i), 𝒜 i := by
    refine (sub_mul_le_mul (sub_mul_le_mul (htop _)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))) (htop _)).trans ?_
    simp_rw [Submodule.iSup_mul, Submodule.mul_iSup]
    exact iSup_le fun i ↦ iSup_le fun j ↦ Submodule.mul_le.mpr fun _ hu _ hy ↦
      Submodule.mem_iSup_of_mem (i + d + j) (Submodule.mem_iSup_of_mem (by omega)
        (SetLike.mul_mem_graded ((Submodule.mul_le.mpr fun _ ha _ hb ↦
          SetLike.mul_mem_graded ha hb) hu) hy))
  exact not_one_mem_iSup_graded 𝒜 (by omega) (hpos (oneMemTwoSidedSpan_iff.mp hret))

/-- `ℕ`-graded specialization: any non-nilpotent homogeneous element of positive degree forces
`1 ≤ filterDim k A` (in fact `filterDim k A = ⊤`). -/
theorem one_le_filterDim_of_natGraded_exists_not_isNilpotent [Nontrivial A]
    [_root_.Algebra.FiniteType k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (h : ∃ d : ℕ, 0 < d ∧ ∃ x ∈ 𝒜 d, ∀ m : ℕ, x ^ m ≠ 0) : (1 : EReal) ≤ filterDim k A := by
  obtain ⟨d, hd, x, hx, hpow⟩ := h
  rw [filterDim_eq_top_of_natGraded_exists_ne_zero 𝒜
    ⟨d, hd, x, hx, by simpa only [pow_one] using hpow 1⟩]
  exact le_top

section ConnectedGradedSubalgebra
variable {R : Type*} [Ring R] [_root_.Algebra k R]

/-- Every finitely generated connected `ℕ`-graded `k`-algebra (`ℛ 0 = span_k {1}`) admits a
finite-dimensional unital generating subspace `V` satisfying `ℛ n ≤ V ^ n` for all `n : ℕ`. -/
theorem exists_isFGGeneratingSubspace_graded_le_pow [_root_.Algebra.FiniteType k R]
    (ℛ : ℕ → Submodule k R) [GradedAlgebra ℛ] (hconn : ℛ 0 = Submodule.span k {1}) :
    ∃ V : Submodule k R, IsFGGeneratingSubspace k V ∧ ∀ n : ℕ, ℛ n ≤ V ^ n := by
  classical
  obtain ⟨s, hs⟩ := _root_.Algebra.FiniteType.out (R := k) (A := R)
  let S : Finset R := s.biUnion fun x ↦ ((DirectSum.decompose ℛ x).support.filter (1 ≤ ·)).image
    fun i ↦ ((DirectSum.decompose ℛ x i : ℛ i) : R)
  have hS_gen : _root_.Algebra.adjoin k (S : Set R) = ⊤ := top_unique <| by
    rw [← hs]; refine _root_.Algebra.adjoin_le fun x hx ↦ ?_
    rw [(DirectSum.sum_support_decompose ℛ x).symm]; refine sum_mem fun i hi ↦ ?_
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (show (DirectSum.decompose ℛ x 0 : R) ∈ Submodule.span k {1} from
          hconn ▸ (DirectSum.decompose ℛ x 0).2)
      rw [← hc, _root_.Algebra.smul_def, mul_one]; exact Subalgebra.algebraMap_mem _ c
    · exact _root_.Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨x, hx, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hpos⟩, rfl⟩⟩))
  let V : Submodule k R := Submodule.span k (insert (1 : R) (S : Set R))
  have h1V : (1 : R) ∈ V := Submodule.subset_span (Set.mem_insert 1 _)
  have hproj_one : ∀ n : ℕ, GradedAlgebra.proj ℛ n (1 : R) ∈ V ^ n := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [pow_zero, GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_same ℛ (SetLike.one_mem_graded ℛ)]
      exact Submodule.one_le.mp le_rfl
    · rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne ℛ (SetLike.one_mem_graded ℛ)
        hn0.symm]; exact Submodule.zero_mem _
  let T : Subalgebra k R :=
    { carrier := { a | ∀ n : ℕ, GradedAlgebra.proj ℛ n a ∈ V ^ n }
      one_mem' := hproj_one, zero_mem' := fun _ ↦ by simp
      add_mem' := fun ha hb n ↦ by rw [map_add]; exact Submodule.add_mem _ (ha n) (hb n)
      algebraMap_mem' := fun c n ↦ by
        rw [show algebraMap k R c = c • (1 : R) by rw [_root_.Algebra.smul_def, mul_one], map_smul]
        exact Submodule.smul_mem _ c (hproj_one n)
      mul_mem' := fun {a b} ha hb n ↦ by
        have hprod : a * b = ∑ i ∈ (DirectSum.decompose ℛ a).support,
            ∑ j ∈ (DirectSum.decompose ℛ b).support,
              GradedAlgebra.proj ℛ i a * GradedAlgebra.proj ℛ j b := by
          conv_lhs => rw [(DirectSum.sum_support_decompose ℛ a).symm,
            (DirectSum.sum_support_decompose ℛ b).symm]
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
        rw [hprod, map_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
        have hmul : GradedAlgebra.proj ℛ i a * GradedAlgebra.proj ℛ j b ∈ ℛ (i + j) :=
          SetLike.mul_mem_graded (DirectSum.decompose ℛ a i).2 (DirectSum.decompose ℛ b j).2
        by_cases hij : i + j = n
        · subst hij; rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same ℛ hmul, pow_add]
          exact Submodule.mul_mem_mul (ha i) (hb j)
        · rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne ℛ hmul hij]
          exact Submodule.zero_mem _ }
  have hT_top : T = ⊤ := top_unique <| by
    rw [← hS_gen]; refine _root_.Algebra.adjoin_le fun g hg n ↦ ?_
    obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp hg; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    have hgd := (DirectSum.decompose ℛ x d).2
    by_cases hdn : d = n
    · subst hdn; rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same ℛ hgd]
      exact pow_le_pow_right' (Submodule.one_le.mpr h1V) (Finset.mem_filter.mp hd).2
        (by rw [pow_one]; exact Submodule.subset_span (Set.mem_insert_of_mem 1 hg))
    · rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne ℛ hgd hdn]
      exact Submodule.zero_mem _
  have hpm : ∀ (a : R) (n : ℕ), GradedAlgebra.proj ℛ n a ∈ V ^ n :=
    fun a n ↦ (show a ∈ T by rw [hT_top]; trivial) n
  exact ⟨V, ⟨Module.Finite.span_of_finite k (Set.Finite.insert 1 S.finite_toSet), h1V,
    top_unique fun a _ ↦ (DirectSum.sum_support_decompose ℛ a).symm ▸
      Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i (hpm a i)⟩,
    fun n a ha ↦ (show GradedAlgebra.proj ℛ n a = a by
      rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same ℛ ha]) ▸ hpm a n⟩

/-- If `⨆ i ≥ 1, ℛ i` is not nilpotent, infinitely many graded pieces `ℛ n` are nonzero. -/
theorem frequently_ne_bot_of_not_isNilpotent_posIdeal (ℛ : ℕ → Submodule k R) [GradedAlgebra ℛ]
    (hnil : ¬ IsNilpotent (⨆ (i : ℕ) (_ : 1 ≤ i), ℛ i)) : ∃ᶠ n : ℕ in atTop, ℛ n ≠ ⊥ := by
  by_contra hnot; rw [not_frequently] at hnot; obtain ⟨N, hN⟩ := eventually_atTop.mp hnot
  let I : Submodule k R := ⨆ (i : ℕ) (_ : 1 ≤ i), ℛ i
  have hpow : ∀ m : ℕ, I ^ m ≤ ⨆ (j : ℕ) (_ : m ≤ j), ℛ j := fun m ↦ by
    induction m with
    | zero =>
      exact pow_zero I ▸ Submodule.one_le.mpr
        (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem le_rfl (SetLike.one_mem_graded ℛ)))
    | succ m ih =>
      rw [pow_succ]; refine (sub_mul_le_mul ih le_rfl).trans ?_
      dsimp only [I]; simp_rw [Submodule.iSup_mul, Submodule.mul_iSup]
      exact iSup₂_le fun j hj ↦ iSup₂_le fun i hi ↦ Submodule.mul_le.mpr fun _ hx _ hy ↦
        Submodule.mem_iSup_of_mem (j + i)
          (Submodule.mem_iSup_of_mem (by omega) (SetLike.mul_mem_graded hx hy))
  refine hnil ⟨max N 1, by
    rw [Submodule.zero_eq_bot]; exact bot_unique <| (hpow (max N 1)).trans <|
      iSup₂_le fun j hj ↦ (not_not.mp (hN j ((le_max_left N 1).trans hj))).le⟩

/-- **Graded subalgebra lower bound (`∃ᶠ` form)**: a finitely generated connected `ℕ`-graded
algebra `R` with `∃ᶠ n, ℛ n ≠ ⊥` embedded in a `ℤ`-graded `A` forces `1 ≤ filterDim k A`. -/
theorem one_le_filterDim_of_frequently_ne_bot_gradedSubalgebra [Nontrivial A]
    [_root_.Algebra.FiniteType k A] [_root_.Algebra.FiniteType k R]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] (ℛ : ℕ → Submodule k R) [GradedAlgebra ℛ]
    (hconn : ℛ 0 = Submodule.span k {1}) (hfreq : ∃ᶠ n : ℕ in atTop, ℛ n ≠ ⊥)
    (φ : R →ₐ[k] A) (hφ_inj : Function.Injective φ)
    (hφ_grad : ∀ n : ℕ, (ℛ n).map φ.toLinearMap ≤ 𝒜 (n : ℤ)) : (1 : EReal) ≤ filterDim k A := by
  obtain ⟨V, hV, hR_le⟩ := exists_isFGGeneratingSubspace_graded_le_pow ℛ hconn
  obtain ⟨U, hU⟩ := exists_isFGGeneratingSubspace_of_finiteType (k := k) (A := A)
  have hVfin : Module.Finite k ↑(V.map φ.toLinearMap) :=
    Module.Finite.of_fg ((Module.Finite.iff_fg.mp hV.finite).map φ.toLinearMap)
  refine one_le_filterDim_of_frequently_homogeneous_mem_pow 𝒜 (hU.sup_left hVfin)
    ⟨1, zero_lt_one, hfreq.mono fun n hn ↦ ?_⟩
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨(n : ℤ), by simp, φ r, ?_, hφ_grad n ⟨r, hr, rfl⟩,
    fun hz ↦ hr0 (hφ_inj (by simpa using hz))⟩
  have hmem : φ r ∈ (V.map φ.toLinearMap) ^ n := by
    rw [← Submodule.map_pow V φ n]; exact ⟨r, hR_le n hr, rfl⟩
  exact (pow_le_pow_left' (le_sup_right : V.map φ.toLinearMap ≤ U ⊔ V.map φ.toLinearMap) n) hmem

/-- Equivalent `∀ n, ∃ d ≥ n` form of `one_le_filterDim_of_frequently_ne_bot_gradedSubalgebra`. -/
theorem one_le_filterDim_of_forall_exists_ne_bot_gradedSubalgebra [Nontrivial A]
    [_root_.Algebra.FiniteType k A] [_root_.Algebra.FiniteType k R]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] (ℛ : ℕ → Submodule k R) [GradedAlgebra ℛ]
    (hconn : ℛ 0 = Submodule.span k {1}) (hinf : ∀ n : ℕ, ∃ d : ℕ, n ≤ d ∧ ℛ d ≠ ⊥)
    (φ : R →ₐ[k] A) (hφ_inj : Function.Injective φ)
    (hφ_grad : ∀ n : ℕ, (ℛ n).map φ.toLinearMap ≤ 𝒜 (n : ℤ)) : (1 : EReal) ≤ filterDim k A :=
  one_le_filterDim_of_frequently_ne_bot_gradedSubalgebra 𝒜 ℛ hconn
    (frequently_atTop.mpr hinf) φ hφ_inj hφ_grad

/-- **Graded subalgebra lower bound (non-nilpotent form)**: if the positive-degree ideal of a
connected `ℕ`-graded `R` is non-nilpotent and embeds into `ℤ`-graded `A`, `1 ≤ filterDim k A`. -/
theorem one_le_filterDim_of_not_isNilpotent_gradedSubalgebra [Nontrivial A]
    [_root_.Algebra.FiniteType k A] [_root_.Algebra.FiniteType k R]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] (ℛ : ℕ → Submodule k R) [GradedAlgebra ℛ]
    (hconn : ℛ 0 = Submodule.span k {1}) (hnil : ¬ IsNilpotent (⨆ (i : ℕ) (_ : 1 ≤ i), ℛ i))
    (φ : R →ₐ[k] A) (hφ_inj : Function.Injective φ)
    (hφ_grad : ∀ n : ℕ, (ℛ n).map φ.toLinearMap ≤ 𝒜 (n : ℤ)) : (1 : EReal) ≤ filterDim k A :=
  one_le_filterDim_of_frequently_ne_bot_gradedSubalgebra 𝒜 ℛ hconn
    (frequently_ne_bot_of_not_isNilpotent_posIdeal ℛ hnil) φ hφ_inj hφ_grad

end ConnectedGradedSubalgebra
end GradedLowerBound

/-! ### Nontrivial separation witnesses -/

section Witnesses

/-- Over a field `k`, `⊤ : Submodule k k` is a finite-dimensional unital generating subspace. -/
theorem isFGGeneratingSubspace_top_field (k : Type*) [Field k] :
    IsFGGeneratingSubspace k (⊤ : Submodule k k) :=
  ⟨inferInstance, Submodule.mem_top, top_unique fun _ _ ↦
    Submodule.mem_iSup_of_mem 1 (by rw [pow_one]; exact Submodule.mem_top)⟩

/-- In any nontrivial `k`-algebra, `⊥` is not a generating subspace (negative witness). -/
theorem not_isFGGeneratingSubspace_bot {k A : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    [Nontrivial A] : ¬ IsFGGeneratingSubspace k (⊥ : Submodule k A) :=
  fun h ↦ one_ne_zero ((Submodule.mem_bot k).mp h.one_mem)

/-- Over a field `k`, the return function of `⊤ : Submodule k k` vanishes identically. -/
@[simp] theorem returnFunctionENat_top_field (k : Type*) [Field k] (n : ℕ) :
    returnFunctionENat k (⊤ : Submodule k k) n = 0 :=
  le_antisymm (returnFunctionENat_le_coe_of_forall fun a _ ha0 ↦
    oneMemTwoSidedSpan_iff_exists_sum.mpr ⟨1, fun _ ↦ a⁻¹, fun _ ↦ 1,
      fun _ ↦ by rw [pow_zero, Submodule.mem_one]; exact ⟨a⁻¹, rfl⟩,
      fun _ ↦ by rw [pow_zero, Submodule.mem_one]; exact ⟨1, rfl⟩,
      by simp [inv_mul_cancel₀ ha0]⟩) zero_le

/-- Over a field `k`, `⊤ : Submodule k k` satisfies `HasFiniteReturn`. -/
theorem hasFiniteReturn_top_field (k : Type*) [Field k] :
    HasFiniteReturn k (⊤ : Submodule k k) := fun _ ↦ by
  rw [returnFunctionENat_top_field]; exact ENat.natCast_ne_top 0

/-- Every field `k` has filter dimension `0` over itself. -/
@[simp] theorem filterDim_field_self (k : Type*) [Field k] : filterDim k k = 0 := by
  rw [filterDim_eq_subspaceReturnGrowth (isFGGeneratingSubspace_top_field k),
    subspaceReturnGrowth_of_hasFiniteReturn (hasFiniteReturn_top_field k)]
  have hfn : (fun n : ℕ ↦ ((Real.log (returnFunctionNat k (⊤ : Submodule k k) n : ℝ) /
      Real.log (n : ℝ) : ℝ) : EReal)) = fun _ ↦ (0 : EReal) := by
    ext n; rw [returnFunctionNat_def, returnFunctionENat_top_field]; simp
  rw [hfn]; exact limsup_const (0 : EReal)

/-- The univariate polynomial ring `k[X]` over a field `k` is not a simple ring. -/
theorem not_isSimpleRing_polynomial (k : Type*) [Field k] : ¬ IsSimpleRing k[X] := fun _ ↦
  Polynomial.X_ne_zero (RingHom.injective (Polynomial.evalRingHom (0 : k)) (by simp))

/-- No finite-dimensional unital generating subspace of `k[X]` has finite return. -/
theorem not_hasFiniteReturn_polynomial (k : Type*) [Field k] {V : Submodule k k[X]}
    (hV : IsFGGeneratingSubspace k V) : ¬ HasFiniteReturn k V :=
  fun hfin ↦ not_isSimpleRing_polynomial k (isSimpleRing_of_hasFiniteReturn hV hfin)

/-- The univariate polynomial algebra `k[X]` over a field `k` has filter dimension `⊤`. -/
@[simp] theorem filterDim_polynomial (k : Type*) [Field k] : filterDim k k[X] = ⊤ :=
  filterDim_eq_top_of_not_isSimpleRing (not_isSimpleRing_polynomial k)

/-- Separation witness (dimension `0`): `filterDim ℚ ℚ = 0`. -/
theorem filterDim_rat_self : filterDim ℚ ℚ = 0 := filterDim_field_self ℚ

/-- Separation witness (dimension `⊤`): `filterDim ℚ ℚ[X] = ⊤`. -/
theorem filterDim_rat_polynomial : filterDim ℚ ℚ[X] = ⊤ := filterDim_polynomial ℚ

/-- Positive witness over `ℚ`: `⊤ : Submodule ℚ ℚ` is a generating subspace with finite return. -/
theorem isFGGeneratingSubspace_and_hasFiniteReturn_rat :
    IsFGGeneratingSubspace ℚ (⊤ : Submodule ℚ ℚ) ∧ HasFiniteReturn ℚ (⊤ : Submodule ℚ ℚ) :=
  ⟨isFGGeneratingSubspace_top_field ℚ, hasFiniteReturn_top_field ℚ⟩

/-- Negative witness over `ℚ`: `⊥ : Submodule ℚ ℚ` is not a generating subspace. -/
theorem not_isFGGeneratingSubspace_bot_rat :
    ¬ IsFGGeneratingSubspace ℚ (⊥ : Submodule ℚ ℚ) := not_isFGGeneratingSubspace_bot

/-- Non-simple separation witness over `ℚ`: `ℚ[X]` is not a simple ring. -/
theorem not_isSimpleRing_rat_polynomial : ¬ IsSimpleRing ℚ[X] := not_isSimpleRing_polynomial ℚ

end Witnesses

end Algebra
