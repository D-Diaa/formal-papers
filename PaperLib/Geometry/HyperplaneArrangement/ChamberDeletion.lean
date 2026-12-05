/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Chamber

/-!
# Chamber Deletion–Restriction, Reciprocal Independence, and NBC Spanning

The Aomoto space `aomotoSpace A` of a finite central hyperplane arrangement
`A : Finset (ℙ K (Module.Dual K V))`, homogeneous degree separation, linear independence of
single-hyperplane reciprocals, chamber deletion–restriction, circuits, broken circuits, and
no-broken-circuit (NBC) spanning over arbitrary fields (without `[Module.Finite K V]` or
`[Nontrivial V]`).

## Main declarations

- **Aomoto space & generators**: `aomotoGen`, `aomotoGenOfForm`, `aomotoSpace`,
  `one_mem_aomotoSpace`, `inv_mem_aomotoSpace`, `aomotoGen_mem_aomotoSpace`,
  `aomotoGenOfForm_mem_aomotoSpace`, `aomotoSpace_eq_span_of_func`, `aomotoSpace_eq_span_of_form`.
- **Homogeneity & single reciprocals**: `aomotoGen_smul`, `eq_zero_of_sum_homog_eq_zero`,
  `exists_mem_hyperplane_mem_centralComplement_erase`, `linearIndependent_inv_hyperplane`.
- **Chamber deletion–restriction**: `IsSplitBy`, `isSplitBy_iff_exists_oppSide`,
  `sameSide_restrictPoint`, `splitChamberEquivRestrict`,
  `natCard_fiber_chamberProj_of_split`, `natCard_fiber_chamberProj_of_not_split`,
  `card_chamber_eq_add_restrictCentral`.
- **Circuits, broken circuits & NBC spanning**: `IsCircuit`, `brokenCircuit`, `IsBrokenCircuit`,
  `nbcSets`, `linearIndependent_pair_of_ne`, `linearIndependent_insert_iff_restrictPoint`,
  `span_aomotoGen_nbcSets_eq_aomotoSpace`, `finiteDimensional_aomotoSpace`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  mem_hyperplane_iff_rep finrank_quotient_hyperplane)

/-! ### 1. Aomoto space and generators -/

section AomotoDef
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma exists_eval_ne_zero (H : ℙ K (Dual K V)) : ∃ w : V, H.rep w ≠ 0 := by
  by_contra h; push Not at h; exact H.rep_ne_zero (LinearMap.ext h)

/-- Every restricted point `restrictPoint hne` is represented by `H'.rep ∘ₗ (hyperplane H).subtype`,
which is nonzero on `hyperplane H`. -/
theorem restrictPoint_eq_mk {H H' : ℙ K (Dual K V)} (hne : H' ≠ H) :
    ∃ hnz : H'.rep.comp (hyperplane H).subtype ≠ 0,
      restrictPoint hne = Projectivization.mk K (H'.rep.comp (hyperplane H).subtype) hnz := by
  have hnz : H'.rep.comp (hyperplane H).subtype ≠ 0 := fun h0 ↦ by
    have htop : (hyperplane H').comap (hyperplane H).subtype = ⊤ := by
      ext ⟨v, hv⟩; have hv0 := LinearMap.congr_fun h0 ⟨v, hv⟩
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply] at hv0
      simp [mem_hyperplane_iff_rep, hv0]
    have h1 := finrank_quotient_hyperplane (restrictPoint hne)
    rw [hyperplane_restrictPoint, htop] at h1
    have : Subsingleton (↥(hyperplane H) ⧸ (⊤ : Submodule K ↥(hyperplane H))) :=
      ⟨fun a b ↦ Quotient.inductionOn₂' a b fun _ _ ↦ (Submodule.Quotient.eq _).mpr trivial⟩
    rw [Module.finrank_zero_of_subsingleton] at h1; omega
  refine ⟨hnz, hyperplane_injective ?_⟩
  rw [hyperplane_restrictPoint, hyperplane_mk]; ext ⟨v, hv⟩; simp [mem_hyperplane_iff_rep]

theorem rep_ne_zero_of_mem_centralComplement {A : Finset (ℙ K (Dual K V))}
    {H : ℙ K (Dual K V)} (hH : H ∈ A) {x : V} (hx : x ∈ centralComplement A) : H.rep x ≠ 0 :=
  mem_hyperplane_iff_rep.not.mp (hx H hH)

theorem smul_mem_centralComplement {A : Finset (ℙ K (Dual K V))} {s : K} (hs : s ≠ 0) {x : V}
    (hx : x ∈ centralComplement A) : s • x ∈ centralComplement A := fun H hH hm ↦ by
  rw [mem_hyperplane_iff_rep, map_smul, smul_eq_mul, mul_eq_zero] at hm
  exact hm.elim hs (rep_ne_zero_of_mem_centralComplement hH hx)

theorem smul_mem_centralComplement_iff {A : Finset (ℙ K (Dual K V))} {s : K}
    (hs : s ≠ 0) {x : V} : s • x ∈ centralComplement A ↔ x ∈ centralComplement A :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hs] using smul_mem_centralComplement (inv_ne_zero hs) h,
    smul_mem_centralComplement hs⟩

theorem mem_centralComplement_erase_of_restrictCentral [DecidableEq (ℙ K (Dual K V))]
    {A : Finset (ℙ K (Dual K V))} {H₀ : ℙ K (Dual K V)} {x₀ : ↥(hyperplane H₀)}
    (hx₀ : x₀ ∈ centralComplement (restrictCentral A H₀)) :
    x₀.1 ∈ centralComplement (A.erase H₀) := fun H hH hm ↦ by
  obtain ⟨hne, hHA⟩ := Finset.mem_erase.mp hH
  exact hx₀ (restrictPoint hne) (mem_restrictCentral_iff.mpr ⟨H, hHA, hne, rfl⟩)
    (by simpa [hyperplane_restrictPoint] using hm)

theorem mem_centralComplement_restrictCentral_of_mem [DecidableEq (ℙ K (Dual K V))]
    {A : Finset (ℙ K (Dual K V))} {H₀ : ℙ K (Dual K V)} {x₀ : V}
    (hx₀A : x₀ ∈ centralComplement (A.erase H₀)) (hx₀H : x₀ ∈ hyperplane H₀) :
    (⟨x₀, hx₀H⟩ : ↥(hyperplane H₀)) ∈ centralComplement (restrictCentral A H₀) :=
  fun K' hK' hm ↦ by
  obtain ⟨H, hHA, hne, rfl⟩ := mem_restrictCentral_iff.mp hK'
  rw [hyperplane_restrictPoint, Submodule.mem_comap, Submodule.coe_subtype] at hm
  exact hx₀A H (Finset.mem_erase.mpr ⟨hne, hHA⟩) hm

/-- If `x₀ ∈ centralComplement (A.erase H₀)` and `H₀.rep w ≠ 0`, then `x₀ + t • w` lies in
`centralComplement A` for all `t` avoiding the finite root set `A.image (-J.rep x₀ / J.rep w)`. -/
theorem add_smul_mem_centralComplement [DecidableEq (ℙ K (Dual K V))] [DecidableEq K]
    {A : Finset (ℙ K (Dual K V))} {H₀ : ℙ K (Dual K V)} {x₀ w : V}
    (hx₀ : x₀ ∈ centralComplement (A.erase H₀)) (hw : H₀.rep w ≠ 0) :
    ∀ t ∉ A.image (fun J ↦ -(J.rep x₀) / J.rep w), x₀ + t • w ∈ centralComplement A := by
  intro t ht J hJA hm; rw [mem_hyperplane_iff_rep, map_add, map_smul, smul_eq_mul] at hm
  by_cases hJw : J.rep w = 0
  · rw [hJw, mul_zero, add_zero] at hm
    exact hx₀ J (Finset.mem_erase.mpr ⟨fun h ↦ hw (h ▸ hJw), hJA⟩) (mem_hyperplane_iff_rep.mpr hm)
  · exact ht (Finset.mem_image.mpr ⟨J, hJA, (eq_div_of_mul_eq hJw (by linear_combination hm)).symm⟩)

/-- The reciprocal-product function `x ↦ ∏ H ∈ S, (H.rep x)⁻¹` on `centralComplement A`. -/
noncomputable def aomotoGen (A S : Finset (ℙ K (Dual K V))) : centralComplement A → K :=
  fun x ↦ ∏ H ∈ S, (H.rep x.1)⁻¹

lemma aomotoGen_def (A S : Finset (ℙ K (Dual K V))) :
    aomotoGen A S = fun x ↦ ∏ H ∈ S, (H.rep x.1)⁻¹ := by rfl

@[simp, grind =] theorem aomotoGen_apply (A S : Finset (ℙ K (Dual K V)))
    (x : centralComplement A) : aomotoGen A S x = ∏ H ∈ S, (H.rep x.1)⁻¹ := by rfl

@[simp] theorem aomotoGen_empty (A : Finset (ℙ K (Dual K V))) : aomotoGen A ∅ = 1 := by ext x; simp

@[simp] theorem aomotoGen_singleton (A : Finset (ℙ K (Dual K V))) (H : ℙ K (Dual K V)) :
    aomotoGen A {H} = fun x ↦ (H.rep x.1)⁻¹ := by ext x; simp

theorem aomotoGen_insert [DecidableEq (ℙ K (Dual K V))] (A S : Finset (ℙ K (Dual K V)))
    {H : ℙ K (Dual K V)} (hH : H ∉ S) :
    aomotoGen A (insert H S) = fun x ↦ (H.rep x.1)⁻¹ * aomotoGen A S x := by
  ext x; simp [Finset.prod_insert hH]

theorem aomotoGen_smul (A S : Finset (ℙ K (Dual K V))) {s : K} (hs : s ≠ 0)
    (x : centralComplement A) :
    aomotoGen A S ⟨s • x.1, smul_mem_centralComplement hs x.2⟩ =
      s ^ (-(S.card : ℤ)) * aomotoGen A S x := by
  simp only [aomotoGen_apply, map_smul, smul_eq_mul, mul_inv, Finset.prod_mul_distrib,
    Finset.prod_const, inv_pow, zpow_neg, zpow_natCast]

/-- The reciprocal-product function `x ↦ ∏ j ∈ S, (α j x)⁻¹` associated with `α : ι → Dual K V`. -/
def aomotoGenOfForm {ι : Type*} (α : ι → Dual K V) (S : Finset ι) (x : V) : K :=
  ∏ j ∈ S, (α j x)⁻¹

lemma aomotoGenOfForm_def {ι : Type*} (α : ι → Dual K V) (S : Finset ι) :
    aomotoGenOfForm α S = fun x ↦ ∏ j ∈ S, (α j x)⁻¹ := by rfl

@[simp, grind =] theorem aomotoGenOfForm_apply {ι : Type*} (α : ι → Dual K V) (S : Finset ι)
    (x : V) : aomotoGenOfForm α S x = ∏ j ∈ S, (α j x)⁻¹ := by rfl

/-- The Aomoto space `AO(A)` of a finite central hyperplane arrangement `A`, defined as the
`K`-subspace of functions `centralComplement A → K` spanned by reciprocal products `aomotoGen A S`
over linearly independent subsets `S ⊆ A`. -/
noncomputable def aomotoSpace (A : Finset (ℙ K (Dual K V))) :
    Submodule K (centralComplement A → K) :=
  Submodule.span K { f : centralComplement A → K |
    ∃ S ⊆ A, LinearIndependent K (fun H : S ↦ (H : ℙ K (Dual K V)).rep) ∧ f = aomotoGen A S }

lemma aomotoSpace_def (A : Finset (ℙ K (Dual K V))) :
    aomotoSpace A = Submodule.span K { f : centralComplement A → K |
      ∃ S ⊆ A, LinearIndependent K (fun H : S ↦ (H : ℙ K (Dual K V)).rep) ∧
        f = aomotoGen A S } := by rfl

/-- Every generator `aomotoGen A S` for a linearly independent `S ⊆ A` lies in `aomotoSpace A`. -/
theorem aomotoGen_mem_aomotoSpace {A S : Finset (ℙ K (Dual K V))} (hS : S ⊆ A)
    (hli : LinearIndependent K (fun H : S ↦ (H : ℙ K (Dual K V)).rep)) :
    aomotoGen A S ∈ aomotoSpace A := Submodule.subset_span ⟨S, hS, hli, rfl⟩

/-- The constant function `1` belongs to `aomotoSpace A`. -/
theorem one_mem_aomotoSpace (A : Finset (ℙ K (Dual K V))) :
    (1 : centralComplement A → K) ∈ aomotoSpace A := by
  simpa using aomotoGen_mem_aomotoSpace (A := A) (S := ∅) (Finset.empty_subset A)
    linearIndependent_empty_type

/-- For every `H ∈ A`, the single-hyperplane reciprocal `x ↦ (H.rep x)⁻¹` lies in
`aomotoSpace A`. -/
theorem inv_mem_aomotoSpace {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)} (hH : H ∈ A) :
    (fun x : centralComplement A ↦ (H.rep x.1)⁻¹) ∈ aomotoSpace A := by
  simpa using aomotoGen_mem_aomotoSpace (A := A) (S := {H}) (Finset.singleton_subset_iff.mpr hH)
    (linearIndependent_unique_iff.mpr (Projectivization.rep_ne_zero _))

/-- Any reciprocal product of linearly independent dual forms defining hyperplanes in `A` restricts
to an element of `aomotoSpace A`. -/
theorem aomotoGenOfForm_mem_aomotoSpace {ι : Type*} {A : Finset (ℙ K (Dual K V))}
    (α : ι → Dual K V) (S : Finset ι)
    (hmem : ∀ j ∈ S, ∃ h : α j ≠ 0, Projectivization.mk K (α j) h ∈ A)
    (hli : LinearIndependent K (fun j : S ↦ α j)) :
    (fun x : centralComplement A ↦ aomotoGenOfForm α S x.1) ∈ aomotoSpace A := by
  classical
  let proj : S → ℙ K (Dual K V) := fun j ↦ Projectivization.mk K (α j.1) (hmem j.1 j.2).choose
  have hunit : ∀ j : S, ∃ c : Kˣ, c • (proj j).rep = α j.1 := fun j ↦
    let ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K (α j.1) (hmem j.1 j.2).choose
    ⟨c⁻¹, by rw [← hc, inv_smul_smul]⟩
  choose c hc using hunit
  have hli_proj : LinearIndependent K (fun j : S ↦ (proj j).rep) :=
    (LinearIndependent.units_smul_iff (fun j : S ↦ (proj j).rep) c).mp
      ((funext hc : (c • fun j : S ↦ (proj j).rep) = fun j : S ↦ α j.1) ▸ hli)
  have hinj : Function.Injective proj := fun a b hp ↦ by_contra fun hab ↦ by
    let f : S → K := fun j ↦ if j = a then 1 else if j = b then -1 else 0
    have h0 : ∑ j : S, f j • (proj j).rep = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩),
        Finset.sum_eq_zero (fun j hj ↦ by
          obtain ⟨hjb, hja⟩ := Finset.mem_erase.mp hj
          simp [f, (Finset.mem_erase.mp hja).1, hjb]), add_zero]
      dsimp only [f]; rw [ite_eq_left rfl, ite_eq_right (Ne.symm hab), ite_eq_left rfl,
        one_smul, neg_one_smul, hp, add_neg_cancel]
    simpa [f] using (Fintype.linearIndependent_iff.mp hli_proj f h0) a
  let S' := Finset.univ.image proj
  let e : S ≃ S' := Equiv.ofBijective (fun j ↦ ⟨proj j, Finset.mem_image_of_mem proj
    (Finset.mem_univ j)⟩) ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨H, hH⟩ ↦
    let ⟨j, _, hj⟩ := Finset.mem_image.mp hH; ⟨j, Subtype.ext hj⟩⟩
  have hfun : (fun x : centralComplement A ↦ aomotoGenOfForm α S x.1) =
      (∏ j : S, ((c j : K)⁻¹)) • aomotoGen A S' := by
    ext x; simp only [aomotoGenOfForm_apply, Pi.smul_apply, smul_eq_mul, aomotoGen_apply]
    have he : ∀ j : S, (proj j).rep = (e j).1.rep := fun _ ↦ rfl
    rw [← Finset.prod_coe_sort S, Finset.prod_congr rfl (fun j _ ↦ by
        rw [← hc j, LinearMap.smul_apply, Units.smul_def, smul_eq_mul, mul_inv, he j]),
      Finset.prod_mul_distrib, ← Finset.prod_coe_sort S',
      Equiv.prod_comp e (fun H : S' ↦ (H.1.rep x.1)⁻¹)]
  rw [hfun]; exact (aomotoSpace A).smul_mem _ (aomotoGen_mem_aomotoSpace (fun H hH ↦
    let ⟨j, _, hj⟩ := Finset.mem_image.mp hH; hj ▸ (hmem j.1 j.2).choose_spec)
    ((linearIndependent_equiv e).mp (by
      change LinearIndependent K (fun j : S ↦ (proj j).rep); exact hli_proj)))

/-- The Aomoto space `aomotoSpace A` is independent of the choice of nonzero defining linear
functional for each hyperplane `H ∈ A`. -/
theorem aomotoSpace_eq_span_of_func (A : Finset (ℙ K (Dual K V))) {f : ℙ K (Dual K V) → Dual K V}
    (hf : ∀ H ∈ A, ∃ h : f H ≠ 0, Projectivization.mk K (f H) h = H) :
    aomotoSpace A = Submodule.span K { g : centralComplement A → K |
      ∃ S ⊆ A, LinearIndependent K (fun H : S ↦ f H.1) ∧
        g = fun x : centralComplement A ↦ aomotoGenOfForm f S x.1 } := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨S, hSA, hli, rfl⟩
    have hunit : ∀ H : S, ∃ c : Kˣ, c • f H.1 = H.1.rep := fun H ↦
      let ⟨h0, hmk⟩ := hf H.1 (hSA H.2)
      let ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K (f H.1) h0; ⟨c, by rw [hc, hmk]⟩
    choose c hc using hunit
    have hlif := (LinearIndependent.units_smul_iff (fun H : S ↦ f H.1) c).mp
      ((funext hc : (c • fun H : S ↦ f H.1) = fun H : S ↦ H.1.rep) ▸ hli)
    have hgen : aomotoGen A S =
        (∏ H : S, (c H : K)⁻¹) • (fun x : centralComplement A ↦ aomotoGenOfForm f S x.1) := by
      ext x; simp only [aomotoGen_apply, Pi.smul_apply, smul_eq_mul, aomotoGenOfForm_apply]
      rw [← Finset.prod_coe_sort S, ← Finset.prod_coe_sort S, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun H _ ↦ by
        rw [← hc H, LinearMap.smul_apply, Units.smul_def, smul_eq_mul, mul_inv]
    rw [hgen]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, hSA, hlif, rfl⟩)
  · rintro _ ⟨S, hSA, hli, rfl⟩
    exact aomotoGenOfForm_mem_aomotoSpace f S
      (fun H hH ↦ let ⟨h0, hmk⟩ := hf H (hSA hH); ⟨h0, hmk.symm ▸ hSA hH⟩) hli

/-- Characterization of `aomotoSpace A` as the span of reciprocal products of linearly independent
subsets of an arbitrary family `α : ι → Dual K V` representing all hyperplanes of `A`. -/
theorem aomotoSpace_eq_span_of_form {ι : Type*} (A : Finset (ℙ K (Dual K V)))
    (α : ι → Dual K V) (hmem : ∀ j, ∃ h : α j ≠ 0, Projectivization.mk K (α j) h ∈ A)
    (hsurj : ∀ H ∈ A, ∃ j, ∃ h : α j ≠ 0, Projectivization.mk K (α j) h = H) :
    aomotoSpace A = Submodule.span K { g : centralComplement A → K |
      ∃ S : Finset ι, LinearIndependent K (fun j : S ↦ α j) ∧
        g = fun x : centralComplement A ↦ aomotoGenOfForm α S x.1 } := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨S, hli, r⟩ ↦
    r ▸ aomotoGenOfForm_mem_aomotoSpace α S (fun j _ ↦ hmem j) hli)
  choose j₀ hj₀ using fun H : A ↦ hsurj H.1 H.2
  let f : ℙ K (Dual K V) → Dual K V := fun H ↦ if hH : H ∈ A then α (j₀ ⟨H, hH⟩) else 0
  have hf : ∀ H ∈ A, ∃ h : f H ≠ 0, Projectivization.mk K (f H) h = H := fun H hH ↦
    ⟨by dsimp only [f]; rw [dite_eq_left hH]; exact (hj₀ ⟨H, hH⟩).1,
     by dsimp only [f]; simp only [dite_eq_left hH]; exact (hj₀ ⟨H, hH⟩).2⟩
  rw [aomotoSpace_eq_span_of_func A hf, Submodule.span_le]
  rintro _ ⟨S, hSA, hli, rfl⟩; let φ : S → ι := fun H ↦ j₀ ⟨H.1, hSA H.2⟩
  have hinj : Function.Injective φ := fun H₁ H₂ heq ↦ by
    have h1 := (hj₀ ⟨H₁.1, hSA H₁.2⟩).2; have h2 := (hj₀ ⟨H₂.1, hSA H₂.2⟩).2
    have hmk : ∀ k₁ k₂ (h₁ : α k₁ ≠ 0) (h₂ : α k₂ ≠ 0), k₁ = k₂ →
        Projectivization.mk K (α k₁) h₁ = Projectivization.mk K (α k₂) h₂ :=
      fun _ _ _ _ h ↦ by subst h; rfl
    exact Subtype.ext (by rw [← h1, ← h2]; exact hmk _ _ _ _ heq)
  let T := Finset.univ.image φ
  let e : S ≃ T := Equiv.ofBijective (fun H ↦ ⟨φ H, Finset.mem_image_of_mem φ
    (Finset.mem_univ H)⟩) ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨j, hj⟩ ↦
    let ⟨H, _, hH⟩ := Finset.mem_image.mp hj; ⟨H, Subtype.ext hH⟩⟩
  have hfun : (fun x : centralComplement A ↦ aomotoGenOfForm f S x.1) =
      fun x : centralComplement A ↦ aomotoGenOfForm α T x.1 := by
    ext x; simp only [aomotoGenOfForm_apply]
    rw [← Finset.prod_coe_sort S, ← Finset.prod_coe_sort T,
      ← Equiv.prod_comp e (fun j : T ↦ (α j.1 x.1)⁻¹)]
    exact Finset.prod_congr rfl fun H _ ↦ by
      have he : (e H).1 = φ H := rfl; rw [he]; dsimp only [f, φ]; rw [dite_eq_left (hSA H.2)]
  have hliT : LinearIndependent K (fun j : T ↦ α j.1) := (linearIndependent_equiv e).mp (by
    have hEq : ((fun j : T ↦ α j.1) ∘ ⇑e) = fun H : S ↦ f H.1 := by
      ext H x; have he : (e H).1 = φ H := rfl
      rw [Function.comp_apply, he]; dsimp only [f, φ]; rw [dite_eq_left (hSA H.2)]
    rw [hEq]; exact hli)
  rw [hfun]; exact Submodule.subset_span ⟨T, hliT, rfl⟩
end AomotoDef

/-! ### 2. Homogeneous degree separation and linear independence of reciprocals -/

section HomogAndSingle
variable {K V : Type*}

/-- **Homogeneous degree separation**: if a finite sum of functions `F k` on `centralComplement A`,
each homogeneous of degree `-k` under positive scalar dilation `x ↦ s • x` (`s > 0`), vanishes
identically, then every summand `F k` vanishes identically. -/
theorem eq_zero_of_sum_homog_eq_zero [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] {A : Finset (ℙ K (Dual K V))} (m : ℕ)
    (F : ℕ → centralComplement A → K)
    (hF : ∀ k ≤ m, ∀ (s : K) (hs : 0 < s) (x : centralComplement A),
      F k ⟨s • x.1, smul_mem_centralComplement hs.ne' x.2⟩ = s ^ (-(k : ℤ)) * F k x)
    (hsum : ∑ k ∈ Finset.range (m + 1), F k = 0) : ∀ k ≤ m, F k = 0 := by
  intro k hk; ext x
  let p : Polynomial K :=
    ∑ j ∈ Finset.range (m + 1), Polynomial.C (F j x) * Polynomial.X ^ (m - j)
  have hroot : ∀ s ∈ Set.Ioi (0 : K), Polynomial.IsRoot p s := fun s hs ↦ by
    have hhs : (0 : K) < s := hs; rw [Polynomial.IsRoot, ← Polynomial.coe_evalRingHom, map_sum]
    have hev : ∀ j ∈ Finset.range (m + 1), (Polynomial.evalRingHom s)
        (Polynomial.C (F j x) * Polynomial.X ^ (m - j)) =
        s ^ m * F j ⟨s • x.1, smul_mem_centralComplement hhs.ne' x.2⟩ := fun j hj ↦ by
      have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, hF j hjle s hhs x, ← zpow_natCast s m, ← zpow_natCast s (m - j)]
      calc F j x * s ^ ((m - j : ℕ) : ℤ)
          = F j x * s ^ ((m : ℤ) + -(j : ℤ)) := by congr 2; omega
        _ = s ^ (m : ℤ) * (s ^ (-(j : ℤ)) * F j x) := by rw [zpow_add₀ hhs.ne']; ring
    rw [Finset.sum_congr rfl hev, ← Finset.mul_sum]
    have hx0 := congrFun hsum ⟨s • x.1, smul_mem_centralComplement hhs.ne' x.2⟩
    rw [Finset.sum_apply] at hx0; simp [hx0]
  have hinf : (Set.Ioi (0 : K)).Infinite := Set.infinite_of_injective_forall_mem
    (fun (a b : ℕ) h ↦ by exact_mod_cast add_right_cancel h :
      Function.Injective (fun n : ℕ ↦ (n : K) + 1)) fun n ↦ Set.mem_Ioi.mpr (by positivity)
  have hcoeff := congrArg (fun q : Polynomial K ↦ q.coeff (m - k))
    (Polynomial.eq_zero_of_infinite_isRoot p (hinf.mono hroot))
  rw [← Polynomial.lcoeff_apply, map_sum, Polynomial.coeff_zero] at hcoeff
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · simpa using hcoeff
  · intro j hj hjk
    exact ite_eq_right fun h ↦ hjk (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega)
  · intro hkmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hkmem

/-- For any finite central arrangement `A` over an infinite field `K` and any hyperplane `H₀`,
there exists a point in `hyperplane H₀` avoiding every other hyperplane of `A`. -/
theorem exists_mem_hyperplane_mem_centralComplement_erase [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (A : Finset (ℙ K (Dual K V))) (H₀ : ℙ K (Dual K V)) :
    ∃ x₀ ∈ hyperplane H₀, ∀ H ∈ A, H ≠ H₀ → x₀ ∉ hyperplane H := by
  obtain ⟨y₀, hy₀⟩ := nonempty_centralComplement_of_infinite (restrictCentral A H₀)
  refine ⟨y₀.1, y₀.2, fun H hHA hne hm ↦ hy₀ (restrictPoint hne)
    (mem_restrictCentral_iff.mpr ⟨H, hHA, hne, rfl⟩) ?_⟩
  simpa [hyperplane_restrictPoint] using hm

/-- Set-level variant of `exists_mem_hyperplane_mem_centralComplement_erase` using `A.erase H₀`. -/
theorem exists_mem_hyperplane_inter_centralComplement_erase [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] [DecidableEq (ℙ K (Dual K V))]
    (A : Finset (ℙ K (Dual K V))) (H₀ : ℙ K (Dual K V)) :
    ∃ x₀ ∈ hyperplane H₀, x₀ ∈ centralComplement (A.erase H₀) := by
  obtain ⟨x₀, hx₀, h⟩ := exists_mem_hyperplane_mem_centralComplement_erase A H₀
  exact ⟨x₀, hx₀, fun H hH ↦ let ⟨hne, hHA⟩ := Finset.mem_erase.mp hH; h H hHA hne⟩

/-- **Linear independence of single-hyperplane reciprocals**: the functions
`x ↦ (H.rep x)⁻¹` (`H ∈ A`) on `centralComplement A` are linearly independent over any infinite
field `K`. -/
theorem linearIndependent_inv_hyperplane [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    (A : Finset (ℙ K (Dual K V))) :
    LinearIndependent K
      (fun H : A ↦ (fun x : centralComplement A ↦ ((H : ℙ K (Dual K V)).rep x.1)⁻¹)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hsum H₀
  obtain ⟨x₀, hx₀H, hx₀A⟩ := exists_mem_hyperplane_inter_centralComplement_erase A H₀.1
  obtain ⟨w, hw⟩ := exists_eval_ne_zero H₀.1
  let L : ℙ K (Dual K V) → Polynomial K :=
    fun J ↦ Polynomial.C (J.rep x₀) + Polynomial.C (J.rep w) * Polynomial.X
  let P : Polynomial K := ∑ H : A, Polynomial.C (c H) * ∏ J ∈ Finset.univ.erase H, L J.1
  let bad : Finset K := A.image fun J ↦ -(J.rep x₀) / J.rep w
  have hroot : ∀ t ∈ (Set.univ \ (bad : Set K)), Polynomial.IsRoot P t := fun t ht ↦ by
    have hcomp := add_smul_mem_centralComplement hx₀A hw t ht.2
    have hevL : ∀ J : ℙ K (Dual K V), (L J).eval t = J.rep (x₀ + t • w) := fun J ↦ by
      simp only [L, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        map_add, map_smul, smul_eq_mul]; ring
    rw [Polynomial.IsRoot, ← Polynomial.coe_evalRingHom, map_sum]
    have hterm : ∀ H : A, (Polynomial.evalRingHom t)
        (Polynomial.C (c H) * ∏ J ∈ Finset.univ.erase H, L J.1) =
        (∏ J : A, J.1.rep (x₀ + t • w)) * (c H * (H.1.rep (x₀ + t • w))⁻¹) := fun H ↦ by
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        ← Polynomial.coe_evalRingHom, map_prod]; simp only [Polynomial.coe_evalRingHom, hevL]
      rw [← Finset.mul_prod_erase Finset.univ (fun J : A ↦ J.1.rep (x₀ + t • w))
        (Finset.mem_univ H)]
      calc c H * ∏ x ∈ Finset.univ.erase H, x.1.rep (x₀ + t • w)
          = (H.1.rep (x₀ + t • w) * (H.1.rep (x₀ + t • w))⁻¹) *
              (c H * ∏ x ∈ Finset.univ.erase H, x.1.rep (x₀ + t • w)) := by
            rw [mul_inv_cancel₀ (rep_ne_zero_of_mem_centralComplement H.2 hcomp), one_mul]
        _ = _ := by ring
    rw [Finset.sum_congr rfl (fun H _ ↦ hterm H), ← Finset.mul_sum]
    have h0 := congrFun hsum ⟨x₀ + t • w, hcomp⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0; rw [h0, mul_zero]
  have h0 := congrArg (Polynomial.eval 0) (Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.infinite_univ.sdiff bad.finite_toSet).mono hroot))
  rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, map_sum] at h0
  have hev0 : ∀ H : A, (Polynomial.evalRingHom 0)
      (Polynomial.C (c H) * ∏ J ∈ Finset.univ.erase H, L J.1) =
      c H * ∏ J ∈ Finset.univ.erase H, J.1.rep x₀ := fun H ↦ by
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      ← Polynomial.coe_evalRingHom, map_prod]; simp [L]
  rw [Finset.sum_congr rfl (fun H _ ↦ hev0 H), Finset.sum_eq_single H₀] at h0
  · refine (mul_eq_zero.mp h0).resolve_right (Finset.prod_ne_zero_iff.mpr fun J hJ ↦ ?_)
    exact rep_ne_zero_of_mem_centralComplement (Finset.mem_erase.mpr
      ⟨fun heq ↦ (Finset.mem_erase.mp hJ).1 (Subtype.ext heq), J.2⟩) hx₀A
  · intro H _ hHne
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hHne.symm, Finset.mem_univ H₀⟩)
      (mem_hyperplane_iff_rep.mp hx₀H), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ H₀) hmem
end HomogAndSingle

/-! ### 3. Chamber deletion–restriction -/

section ChamberDef
variable {K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
/-- A chamber `G : Chamber A` is *split* by `H₀` when `G` intersects `hyperplane H₀`. -/
def IsSplitBy (H₀ : ℙ K (Dual K V)) {A : Finset (ℙ K (Dual K V))} (G : Chamber A) : Prop :=
  ∃ x₀ ∈ G, x₀ ∈ hyperplane H₀

lemma isSplitBy_def (H₀ : ℙ K (Dual K V)) {A : Finset (ℙ K (Dual K V))} (G : Chamber A) :
    IsSplitBy H₀ G ↔ ∃ x₀ ∈ G, x₀ ∈ hyperplane H₀ := by rfl
end ChamberDef

section ChamberDeletionRestriction
variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

private lemma chamber_add_pos_smul_mem {A : Finset (ℙ K (Dual K V))} {G : Chamber A} {u v : V}
    (hu : u ∈ G) (hv : v ∈ G) {a b : K} (ha : 0 < a) (hb : 0 < b) : a • u + b • v ∈ G := by
  rw [← chamberAt_eq_of_mem G.rep_mem, mem_chamberAt_iff]; intro H hH
  have hgu := (sameSide_def _ _ _).mp (G.sameSide_of_mem G.rep_mem hu hH)
  have hgv := (sameSide_def _ _ _).mp (G.sameSide_of_mem G.rep_mem hv hH)
  rw [sameSide_def, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc 0 < a * (H.rep G.rep * H.rep u) + b * (H.rep G.rep * H.rep v) :=
        add_pos (mul_pos ha hgu) (mul_pos hb hgv)
    _ = H.rep G.rep * (a * H.rep u + b * H.rep v) := by ring

private lemma exists_oppSide_near_hyperplane {A : Finset (ℙ K (Dual K V))} {H₀ : ℙ K (Dual K V)}
    {G : Chamber A} {x₀ : V} (hx₀G : x₀ ∈ G) (hx₀H : x₀ ∈ hyperplane H₀) :
    ∃ u ∈ G, ∃ v ∈ G, oppSide H₀ u v ∧ u ∉ hyperplane H₀ ∧ v ∉ hyperplane H₀ := by
  classical
  obtain ⟨w, hw⟩ := exists_eval_ne_zero H₀
  let f : ℙ K (Dual K V) → K := fun H ↦ (H.rep G.rep * H.rep x₀) / (|H.rep G.rep * H.rep w| + 1)
  let bounds := insert (1 : K) (A.image f); let M := bounds.min' (Finset.insert_nonempty 1 _)
  have hMpos : 0 < M := (Finset.lt_min'_iff _ _).mpr fun r hr ↦ (Finset.mem_insert.mp hr).elim
    (· ▸ zero_lt_one) fun hr' ↦ let ⟨H, hHA, hEq⟩ := Finset.mem_image.mp hr'
      hEq ▸ div_pos ((sameSide_def _ _ _).mp (G.sameSide_of_mem G.rep_mem hx₀G hHA)) (by positivity)
  let t : K := M / 2; have htpos : 0 < t := half_pos hMpos
  have hmem_pm : ∀ s : K, (s = t ∨ s = -t) → x₀ + s • w ∈ G := fun s hs ↦ by
    rw [← chamberAt_eq_of_mem G.rep_mem, mem_chamberAt_iff]; intro H hHA
    have hlt : t * (|H.rep G.rep * H.rep w| + 1) < H.rep G.rep * H.rep x₀ :=
      (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le (half_lt_self hMpos)
        (Finset.min'_le bounds (f H) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hHA))))
    rw [sameSide_def, map_add, map_smul, smul_eq_mul, mul_add]
    rcases hs with rfl | rfl
    · nlinarith [htpos, neg_abs_le (H.rep G.rep * H.rep w)]
    · nlinarith [htpos, le_abs_self (H.rep G.rep * H.rep w)]
  refine ⟨x₀ + t • w, hmem_pm t (Or.inl rfl), x₀ + (-t) • w, hmem_pm (-t) (Or.inr rfl), ?_, ?_, ?_⟩
  · rw [oppSide_def, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mem_hyperplane_iff_rep.mp hx₀H, zero_add, zero_add, neg_mul, mul_neg, neg_lt_zero]
    exact mul_self_pos.mpr (mul_ne_zero htpos.ne' hw)
  · intro hm; rw [mem_hyperplane_iff_rep, map_add, map_smul, smul_eq_mul,
      mem_hyperplane_iff_rep.mp hx₀H, zero_add, mul_eq_zero] at hm; exact hm.elim htpos.ne' hw
  · intro hm; rw [mem_hyperplane_iff_rep, map_add, map_smul, smul_eq_mul,
      mem_hyperplane_iff_rep.mp hx₀H, zero_add, mul_eq_zero, neg_eq_zero] at hm
    exact hm.elim htpos.ne' hw

/-- A chamber `G` is split by `H₀` if and only if `G` contains points on opposite open sides of
`H₀`. -/
theorem isSplitBy_iff_exists_oppSide (H₀ : ℙ K (Dual K V)) {A : Finset (ℙ K (Dual K V))}
    (G : Chamber A) : IsSplitBy H₀ G ↔ ∃ u ∈ G, ∃ v ∈ G, oppSide H₀ u v := by
  refine ⟨fun ⟨x₀, hx₀G, hx₀H⟩ ↦ ?_, fun ⟨u, hu, v, hv, ho⟩ ↦ ?_⟩
  · obtain ⟨u, hu, v, hv, ho, -⟩ := exists_oppSide_near_hyperplane hx₀G hx₀H
    exact ⟨u, hu, v, hv, ho⟩
  · rw [oppSide_def] at ho
    have hu0 : H₀.rep u ≠ 0 := fun h ↦ by simp [h] at ho
    have hv0 : H₀.rep v ≠ 0 := fun h ↦ by simp [h] at ho
    rcases lt_or_gt_of_ne hu0 with hu_neg | hu_pos
    · refine ⟨H₀.rep v • u + (-H₀.rep u) • v,
        chamber_add_pos_smul_mem hu hv (by nlinarith) (neg_pos.mpr hu_neg), ?_⟩
      rw [mem_hyperplane_iff_rep, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    · refine ⟨(-H₀.rep v) • u + H₀.rep u • v,
        chamber_add_pos_smul_mem hu hv (neg_pos.mpr (by nlinarith)) hu_pos, ?_⟩
      rw [mem_hyperplane_iff_rep, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

@[simp, grind =] theorem sameSide_restrictPoint {H H' : ℙ K (Dual K V)} (hne : H' ≠ H)
    (u v : ↥(hyperplane H)) : sameSide (restrictPoint hne) u v ↔ sameSide H' u.1 v.1 := by
  obtain ⟨hnz, heq⟩ := restrictPoint_eq_mk hne; rw [heq, sameSide_mk, sameSide_def]; rfl

private lemma splitChamber_mem_sameSide [DecidableEq (ℙ K (Dual K V))]
    {A : Finset (ℙ K (Dual K V))} {H₀ H : ℙ K (Dual K V)} (hH : H ∈ A.erase H₀)
    {G : Chamber (A.erase H₀)} (hG : IsSplitBy H₀ G) {u : V} (hu : u ∈ G) :
    sameSide H u hG.choose :=
  G.sameSide_of_mem hu hG.choose_spec.1 hH

private lemma mem_chamber_iff_sameSide_rep
    {A : Finset (ℙ K (Dual K V))} (C : Chamber A) {v : V} :
    v ∈ C ↔ ∀ H ∈ A, sameSide H C.rep v := by
  conv_lhs => rw [← chamberAt_eq_of_mem C.rep_mem]
  rw [mem_chamberAt_iff]

/-- Bijection between chambers of `A.erase H₀` split by `H₀` and chambers of
`restrictCentral A H₀`. -/
noncomputable def splitChamberEquivRestrict [DecidableEq (ℙ K (Dual K V))]
    (A : Finset (ℙ K (Dual K V))) (H₀ : ℙ K (Dual K V)) :
    {G : Chamber (A.erase H₀) // IsSplitBy H₀ G} ≃ Chamber (restrictCentral A H₀) where
  toFun G := chamberAt (restrictCentral A H₀) (mem_centralComplement_restrictCentral_of_mem
    (G.1.subset_centralComplement G.2.choose_spec.1) G.2.choose_spec.2)
  invFun C := ⟨chamberAt (A.erase H₀)
    (mem_centralComplement_erase_of_restrictCentral C.rep_mem_centralComplement),
    ⟨C.rep.1, self_mem_chamberAt _, C.rep.2⟩⟩
  left_inv G := Subtype.ext <| by
    let hx₀G := G.2.choose_spec.1; let hx₀H := G.2.choose_spec.2
    let C := chamberAt (restrictCentral A H₀)
      (mem_centralComplement_restrictCentral_of_mem (G.1.subset_centralComplement hx₀G) hx₀H)
    refine chamberAt_eq_of_mem ?_; rw [← chamberAt_eq_of_mem hx₀G, mem_chamberAt_iff]
    intro H hH; obtain ⟨hne, hHA⟩ := Finset.mem_erase.mp hH
    simpa [sameSide_restrictPoint] using (mem_chamberAt_iff _).mp C.rep_mem (restrictPoint hne)
      (mem_restrictCentral_iff.mpr ⟨H, hHA, hne, rfl⟩)
  right_inv C := by
    refine Chamber.eq_of_mem_mem (self_mem_chamberAt _) ((mem_chamber_iff_sameSide_rep C).mpr ?_)
    intro K' hK'; obtain ⟨H, hHA, hne, rfl⟩ := mem_restrictCentral_iff.mp hK'
    rw [sameSide_restrictPoint]; dsimp only
    exact splitChamber_mem_sameSide (Finset.mem_erase.mpr ⟨hne, hHA⟩) _ (self_mem_chamberAt _)

/-- Every chamber `G` of `A.erase H₀` split by `H₀` has exactly `2` preimages under
`chamberProj`. -/
theorem natCard_fiber_chamberProj_of_split [DecidableEq (ℙ K (Dual K V))]
    {A : Finset (ℙ K (Dual K V))} {H₀ : ℙ K (Dual K V)} (hH₀ : H₀ ∈ A)
    {G : Chamber (A.erase H₀)} (hs : IsSplitBy H₀ G) :
    Nat.card {C : Chamber A // chamberProj (Finset.erase_subset H₀ A) C = G} = 2 := by
  classical
  obtain ⟨x₀, hx₀G, hx₀H⟩ := hs
  obtain ⟨u, huG, v, hvG, ho, huH, hvH⟩ := exists_oppSide_near_hyperplane hx₀G hx₀H
  have huA : u ∈ centralComplement A := fun H hHA ↦ if hH : H = H₀ then hH ▸ huH
    else G.subset_centralComplement huG H (Finset.mem_erase.mpr ⟨hH, hHA⟩)
  have hvA : v ∈ centralComplement A := fun H hHA ↦ if hH : H = H₀ then hH ▸ hvH
    else G.subset_centralComplement hvG H (Finset.mem_erase.mpr ⟨hH, hHA⟩)
  let Cu := chamberAt A huA; let Cv := chamberAt A hvA
  have hne : Cu ≠ Cv := fun heq ↦ (oppSide_iff_not_sameSide huH hvH).mp ho
    ((mem_chamberAt_iff huA).mp
      (by dsimp only [Cu, Cv] at heq; rw [heq]; exact self_mem_chamberAt hvA) H₀ hH₀)
  have hfilt : (Finset.univ.filter fun C : Chamber A ↦
      chamberProj (Finset.erase_subset H₀ A) C = G) = {Cu, Cv} := by
    ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hproj ↦ ?_, fun hC ↦ hC.elim
      (· ▸ (by rw [chamberProj_chamberAt]; exact chamberAt_eq_of_mem huG))
      (· ▸ (by rw [chamberProj_chamberAt]; exact chamberAt_eq_of_mem hvG))⟩
    have hCG := hproj ▸ subset_chamberProj (Finset.erase_subset H₀ A) C C.rep_mem
    have hCH₀ := C.rep_mem_centralComplement H₀ hH₀
    by_cases hsU : sameSide H₀ u C.rep
    · left; refine (chamberAt_eq_of_mem C.rep_mem).symm.trans (chamberAt_eq_of_mem ?_)
      rw [mem_chamberAt_iff]; intro H hHA
      exact if hH : H = H₀ then hH ▸ hsU
        else G.sameSide_of_mem huG hCG (Finset.mem_erase.mpr ⟨hH, hHA⟩)
    · right; refine (chamberAt_eq_of_mem C.rep_mem).symm.trans (chamberAt_eq_of_mem ?_)
      rw [mem_chamberAt_iff]; intro H hHA
      exact if hH : H = H₀ then hH ▸ sameSide_of_oppSide_oppSide (oppSide_comm.mp ho)
        ((oppSide_iff_not_sameSide huH hCH₀).mpr hsU)
        else G.sameSide_of_mem hvG hCG (Finset.mem_erase.mpr ⟨hH, hHA⟩)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfilt, Finset.card_pair hne]

/-- Every chamber `G` of `A.erase H₀` not split by `H₀` has exactly `1` preimage under
`chamberProj`. -/
theorem natCard_fiber_chamberProj_of_not_split [DecidableEq (ℙ K (Dual K V))]
    {A : Finset (ℙ K (Dual K V))} {H₀ : ℙ K (Dual K V)} (hH₀ : H₀ ∈ A)
    {G : Chamber (A.erase H₀)} (hns : ¬ IsSplitBy H₀ G) :
    Nat.card {C : Chamber A // chamberProj (Finset.erase_subset H₀ A) C = G} = 1 := by
  classical
  have hG_A : G.rep ∈ centralComplement A := fun H hHA ↦
    if hH : H = H₀ then fun hm ↦ hns ⟨G.rep, G.rep_mem, hH ▸ hm⟩
    else G.rep_mem_centralComplement H (Finset.mem_erase.mpr ⟨hH, hHA⟩)
  have hfilt : (Finset.univ.filter fun C : Chamber A ↦
      chamberProj (Finset.erase_subset H₀ A) C = G) = {chamberAt A hG_A} := by
    ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hproj ↦ ?_, fun hC ↦
      hC ▸ (by rw [chamberProj_chamberAt]; exact chamberAt_eq_of_mem G.rep_mem)⟩
    have hCG := hproj ▸ subset_chamberProj (Finset.erase_subset H₀ A) C C.rep_mem
    refine (chamberAt_eq_of_mem C.rep_mem).symm.trans (chamberAt_eq_of_mem ?_)
    rw [mem_chamberAt_iff]; intro H hHA; by_cases hH : H = H₀
    · rcases hH with rfl
      exact not_not.mp fun hns' ↦ hns ((isSplitBy_iff_exists_oppSide H G).mpr
        ⟨G.rep, G.rep_mem, C.rep, hCG,
          (oppSide_iff_not_sameSide (hG_A H hH₀) (C.rep_mem_centralComplement H hH₀)).mpr hns'⟩)
    · exact G.sameSide_of_mem G.rep_mem hCG (Finset.mem_erase.mpr ⟨hH, hHA⟩)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfilt, Finset.card_singleton]

/-- **Chamber deletion–restriction**: for any hyperplane `H₀ ∈ A`, the number of chambers of `A`
equals the number of chambers of `A.erase H₀` plus that of `restrictCentral A H₀`. -/
theorem card_chamber_eq_add_restrictCentral [DecidableEq (ℙ K (Dual K V))]
    {A : Finset (ℙ K (Dual K V))} {H₀ : ℙ K (Dual K V)} (hH₀ : H₀ ∈ A) :
    Fintype.card (Chamber A) =
      Fintype.card (Chamber (A.erase H₀)) + Fintype.card (Chamber (restrictCentral A H₀)) := by
  classical
  have hfib : Fintype.card (Chamber A) = ∑ G : Chamber (A.erase H₀),
      (Finset.univ.filter fun C : Chamber A ↦
        chamberProj (Finset.erase_subset H₀ A) C = G).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := chamberProj (Finset.erase_subset H₀ A)) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hsum : (∑ G : Chamber (A.erase H₀), (Finset.univ.filter fun C : Chamber A ↦
        chamberProj (Finset.erase_subset H₀ A) C = G).card) =
      ∑ G : Chamber (A.erase H₀), (1 + if IsSplitBy H₀ G then 1 else 0) :=
    Finset.sum_congr rfl fun G _ ↦ by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      by_cases hs : IsSplitBy H₀ G
      · rw [ite_eq_left hs, natCard_fiber_chamberProj_of_split hH₀ hs]
      · rw [ite_eq_right hs, natCard_fiber_chamberProj_of_not_split hH₀ hs]
  rw [hfib, hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, Finset.sum_boole, Nat.cast_id]
  congr 1; rw [← Fintype.card_congr (splitChamberEquivRestrict A H₀), Fintype.card_subtype]
end ChamberDeletionRestriction

/-! ### 4. Circuits, broken circuits, and NBC spanning -/

section CircuitsAndNBC
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A finite set of hyperplanes `C` is a *circuit* if the functionals `{H.rep | H ∈ C}` are
linearly dependent while every proper subset is linearly independent. -/
def IsCircuit (C : Finset (ℙ K (Dual K V))) : Prop :=
  ¬ LinearIndependent K (fun H : C ↦ (H : ℙ K (Dual K V)).rep) ∧
  ∀ ⦃S : Finset (ℙ K (Dual K V))⦄, S ⊂ C →
    LinearIndependent K (fun H : S ↦ (H : ℙ K (Dual K V)).rep)

lemma isCircuit_def (C : Finset (ℙ K (Dual K V))) :
    IsCircuit C ↔ ¬ LinearIndependent K (fun H : C ↦ (H : ℙ K (Dual K V)).rep) ∧
      ∀ ⦃S : Finset (ℙ K (Dual K V))⦄, S ⊂ C →
        LinearIndependent K (fun H : S ↦ (H : ℙ K (Dual K V)).rep) := by rfl

theorem IsCircuit.not_linearIndependent {C : Finset (ℙ K (Dual K V))} (hC : IsCircuit C) :
    ¬ LinearIndependent K (fun H : C ↦ (H : ℙ K (Dual K V)).rep) := ((isCircuit_def C).mp hC).1

theorem IsCircuit.linearIndependent_of_ssubset {C : Finset (ℙ K (Dual K V))} (hC : IsCircuit C)
    {S : Finset (ℙ K (Dual K V))} (hSC : S ⊂ C) :
    LinearIndependent K (fun H : S ↦ (H : ℙ K (Dual K V)).rep) := ((isCircuit_def C).mp hC).2 hSC

theorem isCircuit_iff_erase [DecidableEq (ℙ K (Dual K V))] {C : Finset (ℙ K (Dual K V))} :
    IsCircuit C ↔ ¬ LinearIndependent K (fun H : C ↦ (H : ℙ K (Dual K V)).rep) ∧
      ∀ H ∈ C, LinearIndependent K (fun J : C.erase H ↦ (J : ℙ K (Dual K V)).rep) := by
  rw [isCircuit_def]
  refine and_congr_right fun _ ↦ ⟨fun h H hH ↦ h (Finset.erase_ssubset hH), fun h S hS ↦ ?_⟩
  obtain ⟨H, hHC, hHS⟩ := Finset.exists_of_ssubset hS
  exact (h H hHC).comp (fun x : S ↦ ⟨x.1, Finset.subset_erase.mpr ⟨hS.subset, hHS⟩ x.2⟩)
    (fun _ _ heq ↦ Subtype.ext (congrArg (fun z : C.erase H ↦ z.1) heq))

theorem IsCircuit.nonempty {C : Finset (ℙ K (Dual K V))} (hC : IsCircuit C) : C.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hC.1 (by subst h0; exact linearIndependent_empty_type)

theorem IsCircuit.two_le_card {C : Finset (ℙ K (Dual K V))} (hC : IsCircuit C) : 2 ≤ C.card := by
  by_contra hlt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : C.card ≤ 1) with h0 | h1
  · rw [Finset.card_eq_zero] at h0; subst h0; exact hC.1 linearIndependent_empty_type
  · obtain ⟨H, rfl⟩ := Finset.card_eq_one.mp h1
    exact hC.1 (linearIndependent_unique_iff.mpr (by simp [Projectivization.rep_ne_zero]))

theorem exists_circuit_subset_of_not_linearIndependent {S : Finset (ℙ K (Dual K V))}
    (h : ¬ LinearIndependent K (fun H : S ↦ (H : ℙ K (Dual K V)).rep)) :
    ∃ C ⊆ S, IsCircuit C := by
  classical
  let deps := S.powerset.filter fun C : Finset (ℙ K (Dual K V)) ↦
    ¬ LinearIndependent K (fun H : C ↦ (H : ℙ K (Dual K V)).rep)
  obtain ⟨C, hCdeps, hCmin⟩ := Finset.exists_min_image deps Finset.card
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, h⟩⟩
  obtain ⟨hCS, hCdep⟩ := Finset.mem_filter.mp hCdeps
  refine ⟨C, Finset.mem_powerset.mp hCS, hCdep, fun T hTC ↦ by_contra fun hTdep ↦ ?_⟩
  exact absurd (hCmin T (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hTC.subset.trans (Finset.mem_powerset.mp hCS)), hTdep⟩))
    (not_le_of_gt (Finset.card_lt_card hTC))

theorem IsCircuit.exists_relation {C : Finset (ℙ K (Dual K V))} (hC : IsCircuit C) :
    ∃ c : ℙ K (Dual K V) → K, (∀ H ∈ C, c H ≠ 0) ∧ ∑ H ∈ C, c H • H.rep = 0 := by
  classical
  have hnot := hC.1; rw [Fintype.linearIndependent_iff] at hnot; push Not at hnot
  obtain ⟨d, hdsum, H₀, hd₀⟩ := hnot
  let c : ℙ K (Dual K V) → K := fun H ↦ if hH : H ∈ C then d ⟨H, hH⟩ else 0
  have hcsum : ∑ H ∈ C, c H • H.rep = 0 := by
    rw [← Finset.sum_coe_sort C (fun H ↦ c H • H.rep)]
    exact (Finset.sum_congr rfl fun H _ ↦ by simp [c, H.2]).trans hdsum
  refine ⟨c, fun H hHC hcH ↦ ?_, hcsum⟩
  have herase : ∑ J ∈ C.erase H, c J • J.rep = 0 := by
    rw [← Finset.add_sum_erase C (fun J ↦ c J • J.rep) hHC, hcH, zero_smul, zero_add] at hcsum
    exact hcsum
  have hsum' : ∑ x : C.erase H, c x.1 • x.1.rep = 0 := by
    rw [Finset.sum_coe_sort (C.erase H) (fun J ↦ c J • J.rep)]; exact herase
  have hzero := Fintype.linearIndependent_iff.mp ((isCircuit_iff_erase.mp hC).2 H hHC)
    (fun x : C.erase H ↦ c x.1) hsum'
  by_cases hH0 : H₀.1 = H
  · exact hd₀ ((congrArg d (Subtype.ext hH0)).trans (by simpa [c, hHC] using hcH))
  · exact hd₀ (by simpa [c, H₀.2] using hzero ⟨H₀.1, Finset.mem_erase.mpr ⟨hH0, H₀.2⟩⟩)

/-- The *broken circuit* obtained from a nonempty circuit `C` by deleting its minimum element
with respect to `ord`. -/
noncomputable def brokenCircuit (ord : LinearOrder (ℙ K (Dual K V)))
    {C : Finset (ℙ K (Dual K V))} (hC : C.Nonempty) : Finset (ℙ K (Dual K V)) :=
  @Finset.erase _ ord.toDecidableEq C (@Finset.min' _ ord C hC)

lemma brokenCircuit_def (ord : LinearOrder (ℙ K (Dual K V)))
    {C : Finset (ℙ K (Dual K V))} (hC : C.Nonempty) :
    brokenCircuit ord hC = @Finset.erase _ ord.toDecidableEq C (@Finset.min' _ ord C hC) := by rfl

/-- Predicate that `B` is a broken circuit of `A` with respect to `ord`. -/
def IsBrokenCircuit (ord : LinearOrder (ℙ K (Dual K V))) (A B : Finset (ℙ K (Dual K V))) : Prop :=
  ∃ C ⊆ A, ∃ hC : IsCircuit C, B = brokenCircuit ord hC.nonempty

lemma isBrokenCircuit_def (ord : LinearOrder (ℙ K (Dual K V))) (A B : Finset (ℙ K (Dual K V))) :
    IsBrokenCircuit ord A B ↔ ∃ C ⊆ A, ∃ hC : IsCircuit C, B = brokenCircuit ord hC.nonempty := by
  rfl

/-- The finite set of *no-broken-circuit (NBC)* subsets of `A` relative to `ord`. -/
noncomputable def nbcSets (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))) :
    Finset (Finset (ℙ K (Dual K V))) := by
  classical exact A.powerset.filter fun S ↦
    ∀ C ⊆ A, ∀ hC : IsCircuit C, ¬ brokenCircuit ord hC.nonempty ⊆ S

lemma nbcSets_def (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V)))
    [DecidablePred fun S ↦ ∀ C ⊆ A, ∀ hC : IsCircuit C, ¬ brokenCircuit ord hC.nonempty ⊆ S] :
    nbcSets ord A = A.powerset.filter fun S ↦
      ∀ C ⊆ A, ∀ hC : IsCircuit C, ¬ brokenCircuit ord hC.nonempty ⊆ S := by
  classical ext S; simp [nbcSets]

@[simp, grind =] theorem mem_nbcSets_iff (ord : LinearOrder (ℙ K (Dual K V)))
    {A S : Finset (ℙ K (Dual K V))} :
    S ∈ nbcSets ord A ↔
      S ⊆ A ∧ ∀ C ⊆ A, ∀ hC : IsCircuit C, ¬ brokenCircuit ord hC.nonempty ⊆ S := by
  classical simp [nbcSets]

theorem linearIndependent_of_mem_nbcSets {ord : LinearOrder (ℙ K (Dual K V))}
    {A S : Finset (ℙ K (Dual K V))} (hS : S ∈ nbcSets ord A) :
    LinearIndependent K (fun H : S ↦ (H : ℙ K (Dual K V)).rep) := by
  classical
  obtain ⟨hSA, hnbc⟩ := (mem_nbcSets_iff ord).mp hS; by_contra hdep
  obtain ⟨C, hCS, hC⟩ := exists_circuit_subset_of_not_linearIndependent hdep
  exact hnbc C (hCS.trans hSA) hC ((Finset.erase_subset _ _).trans hCS)

theorem nbcSets_subset_of_subset {ord : LinearOrder (ℙ K (Dual K V))}
    {A S T : Finset (ℙ K (Dual K V))} (hTS : T ⊆ S) (hS : S ∈ nbcSets ord A) :
    T ∈ nbcSets ord A := by
  obtain ⟨hSA, hnbc⟩ := (mem_nbcSets_iff ord).mp hS
  exact (mem_nbcSets_iff ord).mpr
    ⟨hTS.trans hSA, fun C hCA hC hsub ↦ hnbc C hCA hC (hsub.trans hTS)⟩

@[simp] theorem nbcSets_empty (ord : LinearOrder (ℙ K (Dual K V))) :
    nbcSets ord (∅ : Finset (ℙ K (Dual K V))) = {∅} := by
  ext S; simp only [mem_nbcSets_iff, Finset.subset_empty, Finset.mem_singleton]
  exact ⟨(·.1), fun h ↦ ⟨h, fun C hC0 hC _ ↦ by subst hC0; exact hC.nonempty.ne_empty rfl⟩⟩

private lemma linearIndependent_insert_sdiff_of_circuit [DecidableEq (ℙ K (Dual K V))]
    {S C : Finset (ℙ K (Dual K V))} {Hmin H : ℙ K (Dual K V)}
    (hli : LinearIndependent K (fun J : S ↦ (J : ℙ K (Dual K V)).rep))
    (hHS : H ∈ S) (hHminS : Hmin ∉ S) (hBsub : C.erase Hmin ⊆ S) (hHminC : Hmin ∈ C)
    (c : ℙ K (Dual K V) → K) (hc0 : ∀ J ∈ C, c J ≠ 0) (hcsum : ∑ J ∈ C, c J • J.rep = 0)
    (hHC : H ∈ C.erase Hmin) :
    LinearIndependent K (fun J : ↥(insert Hmin (S.erase H)) ↦ (J : ℙ K (Dual K V)).rep) := by
  rw [Fintype.linearIndependent_iff]; intro d hdsum J
  let e : ℙ K (Dual K V) → K := fun K' ↦
    if hK' : K' ∈ insert Hmin (S.erase H) then d ⟨K', hK'⟩ else 0
  have hesum : e Hmin • Hmin.rep + ∑ K' ∈ S.erase H, e K' • K'.rep = 0 := by
    have h1 : ∑ K' ∈ insert Hmin (S.erase H), e K' • K'.rep = 0 := by
      rw [← Finset.sum_coe_sort (insert Hmin (S.erase H)) (fun K' ↦ e K' • K'.rep)]
      exact (Finset.sum_congr rfl fun K' _ ↦ by dsimp only [e]; rw [dite_eq_left K'.2]).trans hdsum
    rwa [Finset.sum_insert (fun hm ↦ hHminS (Finset.mem_erase.mp hm).2)] at h1
  have hHmin_eq : c Hmin • Hmin.rep = -∑ K' ∈ C.erase Hmin, c K' • K'.rep := by
    rw [← Finset.add_sum_erase C (fun K' ↦ c K' • K'.rep) hHminC] at hcsum
    exact eq_neg_of_add_eq_zero_left hcsum
  have hScomb : c Hmin • (∑ K' ∈ S.erase H, e K' • K'.rep) -
      e Hmin • (∑ K' ∈ C.erase Hmin, c K' • K'.rep) = 0 := by
    have hmul := congrArg (c Hmin • ·) hesum
    rwa [smul_add, smul_zero, smul_comm (c Hmin) (e Hmin), hHmin_eq, smul_neg,
      neg_add_eq_sub] at hmul
  let g : ℙ K (Dual K V) → K := fun K' ↦
    (if K' ∈ S.erase H then c Hmin * e K' else 0) -
      (if K' ∈ C.erase Hmin then e Hmin * c K' else 0)
  have hgsum : ∑ K' ∈ S, g K' • K'.rep = 0 := by
    have hS1 : ∑ K' ∈ S, (if K' ∈ S.erase H then c Hmin * e K' else 0) • K'.rep =
        c Hmin • ∑ K' ∈ S.erase H, e K' • K'.rep := by
      rw [← Finset.add_sum_erase S _ hHS, ite_eq_right (Finset.notMem_erase H S), zero_smul,
        zero_add, Finset.smul_sum]
      exact Finset.sum_congr rfl fun K' hK' ↦ by rw [ite_eq_left hK', mul_smul]
    have hS2 : ∑ K' ∈ S, (if K' ∈ C.erase Hmin then e Hmin * c K' else 0) • K'.rep =
        e Hmin • ∑ K' ∈ C.erase Hmin, c K' • K'.rep := by
      have hfil : S.filter (· ∈ C.erase Hmin) = C.erase Hmin := by
        ext K'; simp only [Finset.mem_filter]; exact ⟨(·.2), fun h ↦ ⟨hBsub h, h⟩⟩
      have hterm : ∀ K', (if K' ∈ C.erase Hmin then e Hmin * c K' else 0) • K'.rep =
          if K' ∈ C.erase Hmin then (e Hmin * c K') • K'.rep else 0 := fun K' ↦ by
        split_ifs <;> simp
      rw [Finset.sum_congr rfl (fun K' _ ↦ hterm K'), ← Finset.sum_filter, hfil, Finset.smul_sum]
      exact Finset.sum_congr rfl fun K' _ ↦ by rw [mul_smul]
    simp_rw [g, sub_smul, Finset.sum_sub_distrib, hS1, hS2, hScomb]
  have hdmin : e Hmin = 0 := by
    have hgH := (Fintype.linearIndependent_iff.mp hli (fun x : S ↦ g x.1)
      (by rw [Finset.sum_coe_sort S (fun K' ↦ g K' • K'.rep)]; exact hgsum)) ⟨H, hHS⟩
    have hgH' : 0 - e Hmin * c H = 0 := by
      dsimp only [g] at hgH; rw [ite_eq_right (Finset.notMem_erase H S), ite_eq_left hHC] at hgH
      exact hgH
    rw [zero_sub, neg_eq_zero, mul_eq_zero] at hgH'
    exact hgH'.resolve_right (hc0 H (Finset.mem_erase.mp hHC).2)
  have hS0 := Fintype.linearIndependent_iff.mp hli
    (fun x : S ↦ if x.1 ∈ S.erase H then e x.1 else 0) (by
      rw [Finset.sum_coe_sort S (fun K' ↦ (if K' ∈ S.erase H then e K' else 0) • K'.rep),
        ← Finset.add_sum_erase S _ hHS, ite_eq_right (Finset.notMem_erase H S), zero_smul,
        zero_add]
      have h0 := hesum; rw [hdmin, zero_smul, zero_add] at h0
      exact (Finset.sum_congr rfl fun K' hK' ↦ by rw [ite_eq_left hK']).trans h0)
  have hde : d J = e J.1 := by dsimp only [e]; rw [dite_eq_left J.2]
  by_cases hJ : J.1 = Hmin
  · rw [hde, hJ, hdmin]
  · have hJS := (Finset.mem_insert.mp J.2).resolve_left hJ
    have h0 := hS0 ⟨J.1, Finset.erase_subset _ _ hJS⟩
    rw [ite_eq_left hJS] at h0; rw [hde, h0]

private lemma aomotoGen_circuit_elim [DecidableEq (ℙ K (Dual K V))]
    {A S C : Finset (ℙ K (Dual K V))} {Hmin : ℙ K (Dual K V)} (hCA : C ⊆ A)
    (hHminC : Hmin ∈ C) (hHminS : Hmin ∉ S) (hBsub : C.erase Hmin ⊆ S)
    (c : ℙ K (Dual K V) → K) (hcmin : c Hmin ≠ 0) (hcsum : ∑ H ∈ C, c H • H.rep = 0) :
    aomotoGen A S =
      ∑ H ∈ C.erase Hmin, (-(c H / c Hmin)) • aomotoGen A (insert Hmin (S.erase H)) := by
  ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aomotoGen_apply]
  have hmul0 : (∑ H ∈ C, c H * (H.rep x.1 * ∏ J ∈ C, (J.rep x.1)⁻¹)) = 0 := by
    have h0 := LinearMap.congr_fun hcsum x.1
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at h0
    calc (∑ H ∈ C, c H * (H.rep x.1 * ∏ J ∈ C, (J.rep x.1)⁻¹))
        = (∑ H ∈ C, c H * H.rep x.1) * ∏ J ∈ C, (J.rep x.1)⁻¹ := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun H _ ↦ by ring
      _ = 0 := by rw [h0, zero_mul]
  have hsimp : ∀ H ∈ C, c H * (H.rep x.1 * ∏ J ∈ C, (J.rep x.1)⁻¹) =
      c H * ∏ J ∈ C.erase H, (J.rep x.1)⁻¹ := fun H hH ↦ by
    rw [← Finset.mul_prod_erase C (fun J ↦ (J.rep x.1)⁻¹) hH, ← mul_assoc (H.rep x.1),
      mul_inv_cancel₀ (rep_ne_zero_of_mem_centralComplement (hCA hH) x.2), one_mul]
  rw [Finset.sum_congr rfl hsimp, ← Finset.add_sum_erase C _ hHminC] at hmul0
  have hB_prod : ∏ J ∈ C.erase Hmin, (J.rep x.1)⁻¹ =
      -∑ H ∈ C.erase Hmin, (c H / c Hmin) * ∏ J ∈ C.erase H, (J.rep x.1)⁻¹ := by
    have hdiv := congrArg ((c Hmin)⁻¹ * ·) (eq_neg_of_add_eq_zero_left hmul0)
    rw [← mul_assoc, inv_mul_cancel₀ hcmin, one_mul, mul_neg, Finset.mul_sum] at hdiv
    exact hdiv.trans (congrArg Neg.neg (Finset.sum_congr rfl fun H _ ↦ by
      rw [div_eq_mul_inv]; ring))
  conv_lhs => rw [← Finset.union_sdiff_of_subset hBsub, Finset.prod_union Finset.disjoint_sdiff,
    hB_prod, neg_mul, Finset.sum_mul]
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun H hH ↦ ?_
  have hDisjH : Disjoint (C.erase H) (S \ C.erase Hmin) :=
    Finset.disjoint_left.mpr fun J hJ1 hJ2 ↦ by
      rw [Finset.mem_sdiff] at hJ2
      exact if hJmin : J = Hmin then hHminS (hJmin ▸ hJ2.1)
        else hJ2.2 (Finset.mem_erase.mpr ⟨hJmin, (Finset.mem_erase.mp hJ1).2⟩)
  have hUnionH : C.erase H ∪ (S \ C.erase Hmin) = insert Hmin (S.erase H) := by
    ext J; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
    refine ⟨?_, ?_⟩
    · rintro (⟨hJH, hJC⟩ | ⟨hJS, hJB⟩)
      · exact if hJmin : J = Hmin then Or.inl hJmin
          else Or.inr ⟨hJH, hBsub (Finset.mem_erase.mpr ⟨hJmin, hJC⟩)⟩
      · exact Or.inr ⟨fun heq ↦ hJB (Finset.mem_erase.mp (heq ▸ hH)), hJS⟩
    · rintro (rfl | ⟨hJH, hJS⟩)
      · exact Or.inl ⟨(Finset.mem_erase.mp hH).1.symm, hHminC⟩
      · exact if hJB : J ∈ C.erase Hmin then Or.inl ⟨hJH, (Finset.mem_erase.mp hJB).2⟩
          else Or.inr ⟨hJS, fun ⟨h1, h2⟩ ↦ hJB (Finset.mem_erase.mpr ⟨h1, h2⟩)⟩
  calc -((c H / c Hmin) * (∏ J ∈ C.erase H, (J.rep x.1)⁻¹) *
        ∏ J ∈ S \ C.erase Hmin, (J.rep x.1)⁻¹)
      = -(c H / c Hmin) * ((∏ J ∈ C.erase H, (J.rep x.1)⁻¹) *
        ∏ J ∈ S \ C.erase Hmin, (J.rep x.1)⁻¹) := by ring
    _ = -(c H / c Hmin) * ∏ J ∈ insert Hmin (S.erase H), (J.rep x.1)⁻¹ := by
        rw [← Finset.prod_union hDisjH, hUnionH]

/-- **NBC spanning theorem**: the reciprocal products `{aomotoGen A S | S ∈ nbcSets ord A}` span
the entire Aomoto space `aomotoSpace A`. -/
theorem span_aomotoGen_nbcSets_eq_aomotoSpace (ord : LinearOrder (ℙ K (Dual K V)))
    (A : Finset (ℙ K (Dual K V))) :
    Submodule.span K (aomotoGen A '' (nbcSets ord A : Set (Finset (ℙ K (Dual K V))))) =
      aomotoSpace A := by
  classical
  let _ := ord
  let W := Submodule.span K (aomotoGen A '' (nbcSets ord A : Set (Finset (ℙ K (Dual K V)))))
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨S, hS, r⟩ ↦ r ▸ aomotoGen_mem_aomotoSpace
    ((mem_nbcSets_iff ord).mp hS).1 (linearIndependent_of_mem_nbcSets hS))
    (Submodule.span_le.mpr ?_)
  let wt : Finset (ℙ K (Dual K V)) → ℕ :=
    fun S ↦ ∑ H ∈ S, (A.filter (fun J ↦ ord.lt J H)).card
  have hmemW : ∀ n : ℕ, ∀ S ⊆ A, LinearIndependent K (fun H : S ↦ (H : ℙ K (Dual K V)).rep) →
      wt S ≤ n → aomotoGen A S ∈ W := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hSA hli hwt
      by_cases hnbc : S ∈ nbcSets ord A
      · exact Submodule.subset_span ⟨S, hnbc, rfl⟩
      · rw [mem_nbcSets_iff] at hnbc; push Not at hnbc
        obtain ⟨C, hCA, hC, hBsub⟩ := hnbc hSA
        let Hmin := C.min' hC.nonempty; have hHmin_mem := Finset.min'_mem C hC.nonempty
        have hHmin_not_S : Hmin ∉ S := fun hmem ↦ hC.1 (hli.comp (fun H : C ↦ ⟨H.1,
          if heq : H.1 = Hmin then heq ▸ hmem else hBsub (Finset.mem_erase.mpr ⟨heq, H.2⟩)⟩)
          (fun _ _ h ↦ Subtype.ext (congrArg (fun z : S ↦ z.1) h)))
        obtain ⟨c, hc0, hcsum⟩ := hC.exists_relation
        rw [aomotoGen_circuit_elim hCA hHmin_mem hHmin_not_S hBsub c (hc0 Hmin hHmin_mem) hcsum]
        refine Submodule.sum_mem W fun H hH ↦ Submodule.smul_mem W _ ?_
        have hHS := hBsub hH
        have hHmin_lt : Hmin < H := lt_of_le_of_ne
          (Finset.min'_le C H (Finset.mem_erase.mp hH).2) (Finset.mem_erase.mp hH).1.symm
        have hlt_w : (A.filter (fun J ↦ ord.lt J Hmin)).card <
            (A.filter (fun J ↦ ord.lt J H)).card := Finset.card_lt_card
          ((Finset.ssubset_iff_of_subset fun J hJ ↦ let ⟨hJA, hJH⟩ := Finset.mem_filter.mp hJ
            Finset.mem_filter.mpr ⟨hJA, lt_trans hJH hHmin_lt⟩).mpr
            ⟨Hmin, Finset.mem_filter.mpr ⟨hCA hHmin_mem, hHmin_lt⟩, by simp⟩)
        have hwt_lt : wt (insert Hmin (S.erase H)) < wt S := by
          simp only [wt]; rw [Finset.sum_insert (fun hm ↦ hHmin_not_S (Finset.mem_erase.mp hm).2),
            ← Finset.add_sum_erase S _ hHS]; omega
        exact ih _ (lt_of_lt_of_le hwt_lt hwt) _ (Finset.insert_subset_iff.mpr
          ⟨hCA hHmin_mem, (Finset.erase_subset _ _).trans hSA⟩)
          (linearIndependent_insert_sdiff_of_circuit hli hHS hHmin_not_S hBsub
            hHmin_mem c hc0 hcsum hH) le_rfl
  rintro _ ⟨S, hSA, hli, rfl⟩; exact hmemW (wt S) S hSA hli le_rfl

/-- `aomotoSpace A` is finite-dimensional over `K` for every finite arrangement `A` and arbitrary
field `K` (without `[Module.Finite K V]`). -/
theorem finiteDimensional_aomotoSpace (A : Finset (ℙ K (Dual K V))) :
    Module.Finite K (aomotoSpace A) := by
  classical
  let ord : LinearOrder (ℙ K (Dual K V)) := linearOrderOfSTO WellOrderingRel
  rw [← span_aomotoGen_nbcSets_eq_aomotoSpace ord A]
  exact Module.Finite.span_of_finite K ((Finset.finite_toSet (nbcSets ord A)).image _)

instance instModuleFiniteAomotoSpace (A : Finset (ℙ K (Dual K V))) :
    Module.Finite K (aomotoSpace A) := finiteDimensional_aomotoSpace A

/-- Two distinct hyperplanes `A ≠ B` in projective dual space have linearly independent defining
functionals `A.rep` and `B.rep`. -/
theorem linearIndependent_pair_of_ne [DecidableEq (ℙ K (Dual K V))] {A B : ℙ K (Dual K V)}
    (hAB : A ≠ B) :
    LinearIndependent K (fun X : ↥({A, B} : Finset (ℙ K (Dual K V))) ↦ X.1.rep) := by
  rw [Fintype.linearIndependent_iff]; intro f hf X
  let f' : ℙ K (Dual K V) → K := fun Y ↦ if hY : Y ∈ ({A, B} : Finset _) then f ⟨Y, hY⟩ else 0
  have hf' : f ⟨A, Finset.mem_insert_self A ({B} : Finset _)⟩ • A.rep +
      f ⟨B, Finset.mem_insert_of_mem (Finset.mem_singleton_self B)⟩ • B.rep = 0 := by
    have hsum' : ∑ Y ∈ ({A, B} : Finset _), f' Y • Y.rep = 0 := by
      rw [← Finset.sum_coe_sort ({A, B} : Finset _) (fun Y ↦ f' Y • Y.rep)]
      exact (Finset.sum_congr rfl fun Y _ ↦ by dsimp only [f']; rw [dite_eq_left Y.2]).trans hf
    rw [Finset.sum_pair hAB] at hsum'; dsimp only [f'] at hsum'
    rw [dite_eq_left (Finset.mem_insert_self A ({B} : Finset _)),
      dite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self B))] at hsum'; exact hsum'
  have hfA : f ⟨A, Finset.mem_insert_self A ({B} : Finset _)⟩ = 0 := by
    by_contra ha0; apply hAB; rw [← A.mk_rep, ← B.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨-(f ⟨B, Finset.mem_insert_of_mem (Finset.mem_singleton_self B)⟩ /
      f ⟨A, Finset.mem_insert_self A ({B} : Finset _)⟩), ?_⟩
    have h1 := congrArg ((f ⟨A, Finset.mem_insert_self A ({B} : Finset _)⟩)⁻¹ • ·) hf'
    rw [smul_add, smul_zero, smul_smul, inv_mul_cancel₀ ha0, one_smul, smul_smul] at h1
    rw [div_eq_mul_inv, mul_comm, neg_smul]; exact (eq_neg_of_add_eq_zero_left h1).symm
  have hfB : f ⟨B, Finset.mem_insert_of_mem (Finset.mem_singleton_self B)⟩ = 0 := by
    rw [hfA, zero_smul, zero_add, smul_eq_zero] at hf'
    exact hf'.resolve_right (Projectivization.rep_ne_zero B)
  rcases Finset.mem_insert.mp X.2 with hXA | hXB
  · rw [show X = ⟨A, Finset.mem_insert_self A ({B} : Finset _)⟩ from Subtype.ext hXA, hfA]
  · rw [show X = ⟨B, Finset.mem_insert_of_mem (Finset.mem_singleton_self B)⟩ from
      Subtype.ext (Finset.mem_singleton.mp hXB), hfB]

/-- Inserting `H₀ ∉ T` preserves linear independence of defining functionals if and only if the
restrictions `{restrictPoint H | H ∈ T}` on `hyperplane H₀` are linearly independent. -/
theorem linearIndependent_insert_iff_restrictPoint [DecidableEq (ℙ K (Dual K V))]
    {H₀ : ℙ K (Dual K V)} {T : Finset (ℙ K (Dual K V))} (hT0 : H₀ ∉ T) :
    LinearIndependent K (fun H : ↥(insert H₀ T) ↦ (H : ℙ K (Dual K V)).rep) ↔
      LinearIndependent K (fun H : T ↦
        (restrictPoint (fun heq : H.1 = H₀ ↦ hT0 (heq ▸ H.2))).rep) := by
  let res : Dual K V →ₗ[K] Dual K ↥(hyperplane H₀) := (hyperplane H₀).subtype.dualMap
  have hres0 : res H₀.rep = 0 := by ext ⟨v, hv⟩; exact mem_hyperplane_iff_rep.mp hv
  have hker_res : ∀ α : Dual K V, res α = 0 → ∃ c : K, α = c • H₀.rep := fun α hα ↦ by
    obtain ⟨w, hw⟩ := exists_eval_ne_zero H₀
    refine ⟨α w / H₀.rep w, LinearMap.ext fun v ↦ ?_⟩
    have hv : v - (H₀.rep v / H₀.rep w) • w ∈ hyperplane H₀ := by
      rw [mem_hyperplane_iff_rep, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
    have h0 := LinearMap.congr_fun hα ⟨_, hv⟩
    simp only [res, LinearMap.dualMap_apply, Submodule.coe_subtype, map_sub, map_smul,
      smul_eq_mul, LinearMap.zero_apply, sub_eq_zero] at h0
    simp only [LinearMap.smul_apply, smul_eq_mul, h0]; field_simp [hw]
  have hscale : ∀ H : T, ∃ u : Kˣ,
      u • (restrictPoint (fun heq : H.1 = H₀ ↦ hT0 (heq ▸ H.2))).rep = res H.1.rep := fun H ↦
    let hne : H.1 ≠ H₀ := fun heq ↦ hT0 (heq ▸ H.2); let ⟨hnz, hmk⟩ := restrictPoint_eq_mk hne
    let ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K (res H.1.rep) hnz
    ⟨u⁻¹, by
      have hmk' : (restrictPoint hne).rep = (Projectivization.mk K (res H.1.rep) hnz).rep :=
        congrArg Projectivization.rep hmk
      change (u⁻¹ : Kˣ) • (restrictPoint hne).rep = res H.1.rep; rw [hmk', ← hu, inv_smul_smul]⟩
  choose u hu using hscale
  have hres_iff : LinearIndependent K (fun H : T ↦ res H.1.rep) ↔
      LinearIndependent K (fun H : T ↦
        (restrictPoint (fun heq : H.1 = H₀ ↦ hT0 (heq ▸ H.2))).rep) := by
    have hEq : (u • fun H : T ↦ (restrictPoint (fun heq : H.1 = H₀ ↦ hT0 (heq ▸ H.2))).rep) =
        fun H : T ↦ res H.1.rep := funext hu
    rw [← LinearIndependent.units_smul_iff
      (fun H : T ↦ (restrictPoint (fun heq : H.1 = H₀ ↦ hT0 (heq ▸ H.2))).rep) u, hEq]
  rw [← hres_iff]; refine ⟨fun hli ↦ ?_, fun hli ↦ ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc H
    have hker : res (∑ J : T, c J • J.1.rep) = 0 := by simp only [map_sum, map_smul]; exact hc
    obtain ⟨c₀, hc₀⟩ := hker_res _ hker
    let d : ↥(insert H₀ T) → K := fun X ↦
      if hX : X.1 = H₀ then -c₀ else c ⟨X.1, (Finset.mem_insert.mp X.2).resolve_left hX⟩
    let d' : ℙ K (Dual K V) → K := fun X ↦ if hX : X ∈ insert H₀ T then d ⟨X, hX⟩ else 0
    have hdsum : ∑ X : ↥(insert H₀ T), d X • X.1.rep = 0 := by
      rw [Finset.sum_congr rfl (fun X _ ↦ show d X • X.1.rep = d' X.1 • X.1.rep by
          dsimp only [d']; rw [dite_eq_left X.2]),
        Finset.sum_coe_sort (insert H₀ T) (fun X ↦ d' X • X.rep), Finset.sum_insert hT0,
        ← Finset.sum_coe_sort T (fun J ↦ d' J • J.rep)]
      have hdT : ∑ J : T, d' J.1 • J.1.rep = ∑ J : T, c J • J.1.rep :=
        Finset.sum_congr rfl fun J _ ↦ by simp [d', d, show J.1 ≠ H₀ from fun h ↦ hT0 (h ▸ J.2)]
      rw [show d' H₀ = -c₀ by simp [d', d], hdT, hc₀, neg_smul, neg_add_cancel]
    simpa [d, show H.1 ≠ H₀ from fun h ↦ hT0 (h ▸ H.2)] using
      (Fintype.linearIndependent_iff.mp hli d hdsum) ⟨H.1, Finset.mem_insert_of_mem H.2⟩
  · rw [Fintype.linearIndependent_iff]; intro d hd X
    let d' : ℙ K (Dual K V) → K := fun Y ↦ if hY : Y ∈ insert H₀ T then d ⟨Y, hY⟩ else 0
    have hd'sum : d' H₀ • H₀.rep + ∑ J ∈ T, d' J • J.rep = 0 := by
      rw [← Finset.sum_insert (f := fun Y ↦ d' Y • Y.rep) hT0,
        ← Finset.sum_coe_sort (insert H₀ T) (fun Y ↦ d' Y • Y.rep)]
      exact (Finset.sum_congr rfl fun Y _ ↦ by dsimp only [d']; rw [dite_eq_left Y.2]).trans hd
    have h1 := congrArg res hd'sum
    rw [map_add, map_smul, hres0, smul_zero, zero_add, map_sum, map_zero,
      ← Finset.sum_coe_sort T (fun J ↦ res (d' J • J.rep))] at h1; simp only [map_smul] at h1
    have hT0' := Fintype.linearIndependent_iff.mp hli (fun J ↦ d' J.1) h1
    have hd₀ : d' H₀ = 0 := by
      have h0 : ∑ J ∈ T, d' J • J.rep = 0 := by
        rw [← Finset.sum_coe_sort T (fun J ↦ d' J • J.rep)]
        exact Finset.sum_eq_zero fun J _ ↦ by rw [hT0' J, zero_smul]
      rw [h0, add_zero, smul_eq_zero] at hd'sum
      exact hd'sum.resolve_right (Projectivization.rep_ne_zero H₀)
    have hd_eq : d X = d' X.1 := by dsimp only [d']; rw [dite_eq_left X.2]
    by_cases hX : X.1 = H₀
    · rw [hd_eq, hX, hd₀]
    · rw [hd_eq]; exact hT0' ⟨X.1, (Finset.mem_insert.mp X.2).resolve_left hX⟩
end CircuitsAndNBC

end HyperplaneArrangement
