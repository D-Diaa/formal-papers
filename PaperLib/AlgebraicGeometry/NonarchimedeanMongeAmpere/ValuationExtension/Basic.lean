module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.PolyValuations

import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Valuation Subring Extensions and Finite Residue Degree

Constructs the additive value group `ValGroup V` and `k`-algebra valuation
`algebraValuationOfValuationSubring V hk` attached to a valuation subring `V : ValuationSubring K`
containing `k`, proves Chevalley's valuation-subring extension theorem
`exists_valuationSubring_comap_eq`, and establishes finiteness of the residue field extension
`finiteDimensional_residueField_extension` for extensions of the lexicographic flag valuation on
`FractionRing (MvPolynomial (Fin d) k)`.

## Main declarations

- `AlgebraicGeometry.CutkoskyProof.ValGroup`: additive value group attached to a valuation subring.
- `AlgebraicGeometry.CutkoskyProof.algebraValuationOfValuationSubring`,
  `valuationSubring_algebraValuationOfValuationSubring`,
  `algebraValuationOfValuationSubring_surjective`: `k`-algebra valuation constructed from a
  valuation subring containing `k`.
- `AlgebraicGeometry.CutkoskyProof.exists_valuationSubring_comap_eq`: Chevalley's extension theorem
  for valuation subrings across a field extension `K / F`.
- `AlgebraicGeometry.CutkoskyProof.finiteDimensional_residueField_extension`: finite residue degree
  for valuation extensions over `(lexFlagValFrac k d).valuationSubring`.
-/

public section

universe u

namespace AlgebraicGeometry.CutkoskyProof

section ExtensionBasic

/-- Additive value group attached to a valuation subring `V : ValuationSubring K`. -/
abbrev ValGroup {K : Type u} [Field K] (V : ValuationSubring K) : Type u :=
  Additive (OrderDual V.ValueGroupˣ)

/-- Build an `AlgebraValuation k K (ValGroup V)` from a valuation subring `V` containing `k`. -/
noncomputable def algebraValuationOfValuationSubring {k K : Type u} [Field k] [Field K]
    [Algebra k K] (V : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ V) :
    AlgebraValuation k K (ValGroup V) where
  toFun x := by
    classical
    exact if hx : x = 0 then ⊤
    else ((Additive.ofMul (OrderDual.toDual
      (Units.mk0 (V.valuation x) ((Valuation.ne_zero_iff V.valuation).mpr hx))) : ValGroup V) :
        WithTop (ValGroup V))
  map_zero' := by
    classical
    simp
  eq_zero_of_map_eq_top' {x} hx := by
    classical
    by_contra hne
    simp only [hne, ↓reduceDIte] at hx
    exact WithTop.coe_ne_top hx
  min_le_map_add' x y := by
    classical
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    by_cases hxy : x + y = 0
    · simp [hxy]
    simp only [hx, hy, hxy, ↓reduceDIte, ← WithTop.coe_min, WithTop.coe_le_coe]
    rcases le_max_iff.mp (V.valuation.map_add x y) with hle | hle
    · exact min_le_of_left_le hle
    · exact min_le_of_right_le hle
  map_smul_ne_zero' {c} hc x := by
    classical
    have hc1 : V.valuation (algebraMap k K c) = 1 := by
      have hle1 : V.valuation (algebraMap k K c) ≤ 1 := (V.valuation_le_one_iff _).mpr (hk c)
      have hle2 : V.valuation (algebraMap k K c⁻¹) ≤ 1 := (V.valuation_le_one_iff _).mpr (hk c⁻¹)
      have hmul : V.valuation (algebraMap k K c) * V.valuation (algebraMap k K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      by_contra hne
      exact (mul_lt_one_of_lt_of_le (lt_of_le_of_ne hle1 hne) hle2).ne hmul
    by_cases hx : x = 0
    · simp [hx]
    have hcx : c • x ≠ 0 := smul_ne_zero hc hx
    simp only [hcx, hx, ↓reduceDIte, WithTop.coe_eq_coe]
    apply Additive.toMul.injective
    apply OrderDual.ofDual.injective
    apply Units.ext
    simp [Algebra.smul_def, map_mul, hc1]
  map_one' := by
    classical
    simp only [one_ne_zero, ↓reduceDIte, ← WithTop.coe_zero, WithTop.coe_eq_coe]
    apply Additive.toMul.injective
    apply OrderDual.ofDual.injective
    apply Units.ext
    simp
  map_mul' x y := by
    classical
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [mul_ne_zero hx hy, hx, hy, ↓reduceDIte, ← WithTop.coe_add, WithTop.coe_eq_coe]
    apply Additive.toMul.injective
    apply OrderDual.ofDual.injective
    apply Units.ext
    simp [map_mul]

/-- The valuation subring of `algebraValuationOfValuationSubring V hk` equals `V`. -/
@[simp, grind =]
theorem valuationSubring_algebraValuationOfValuationSubring {k K : Type u} [Field k] [Field K]
    [Algebra k K] (V : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ V) :
    (algebraValuationOfValuationSubring V hk).valuationSubring = V := by
  classical
  ext x
  rw [(algebraValuationOfValuationSubring V hk).mem_valuationSubring_iff, ← V.valuation_le_one_iff]
  by_cases hx : x = 0
  · simp [hx]
  · change (0 : WithTop (ValGroup V)) ≤
      (if hx' : x = 0 then ⊤ else _) ↔ _
    simp only [hx, ↓reduceDIte, ← WithTop.coe_zero, WithTop.coe_le_coe]
    change (V.valuation x : V.ValueGroup) ≤ 1 ↔ _
    rfl

/-- `algebraValuationOfValuationSubring V hk` surjects onto `ValGroup V`. -/
theorem algebraValuationOfValuationSubring_surjective {k K : Type u} [Field k] [Field K]
    [Algebra k K] (V : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ V) (γ : ValGroup V) :
    ∃ x : K, algebraValuationOfValuationSubring V hk x = (γ : WithTop (ValGroup V)) := by
  classical
  obtain ⟨x, hx⟩ := V.valuation_surjective (OrderDual.ofDual (Additive.toMul γ)).1
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    exact (OrderDual.ofDual (Additive.toMul γ)).ne_zero hx.symm
  refine ⟨x, ?_⟩
  change (if hx' : x = 0 then ⊤ else _) = _
  simp only [hx0, ↓reduceDIte, WithTop.coe_eq_coe]
  apply Additive.toMul.injective
  apply OrderDual.ofDual.injective
  apply Units.ext
  simpa using hx

/-- Every valuation subring `V₀` of a subfield `F` extends to a valuation subring `V` of `K`
satisfying `V.comap (algebraMap F K) = V₀`. -/
theorem exists_valuationSubring_comap_eq {F K : Type u} [Field F] [Field K] [Algebra F K]
    (V₀ : ValuationSubring F) :
    ∃ V : ValuationSubring K, V.comap (algebraMap F K) = V₀ := by
  let S : Subring K := V₀.toSubring.map (algebraMap F K)
  let e : V₀ ≃+* S :=
    RingEquiv.ofBijective
      ((algebraMap F K).restrict V₀.toSubring S fun _ hx ↦ ⟨_, hx, rfl⟩)
      ⟨fun a b hab ↦ Subtype.ext ((algebraMap F K).injective (congrArg Subtype.val hab)),
        fun ⟨_, ⟨a, ha, rfl⟩⟩ ↦ ⟨⟨a, ha⟩, rfl⟩⟩
  let _ : IsLocalRing S := e.isLocalRing
  let L : LocalSubring K := { toSubring := S, isLocalRing := inferInstance }
  obtain ⟨V, hLV⟩ := L.exists_le_valuationSubring
  refine ⟨V, (ValuationSubring.eq_of_le_of_nonunits_le ?_ ?_).symm⟩
  · intro x hx
    exact hLV.1 (show algebraMap F K x ∈ S from ⟨x, hx, rfl⟩)
  · intro x hx
    have hnonunit₀ : ¬ IsUnit (⟨x, ValuationSubring.nonunits_subset hx⟩ : V₀) :=
      (IsLocalRing.mem_maximalIdeal _).mp (ValuationSubring.coe_mem_nonunits_iff.mp hx)
    have hnonunitS : ¬ IsUnit (e ⟨x, ValuationSubring.nonunits_subset hx⟩) := fun hu ↦ by
      obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp hu
      refine hnonunit₀ (isUnit_iff_exists_inv.mpr ⟨e.symm u, ?_⟩)
      have h1 := congrArg e.symm hu'
      simpa using h1
    let _ : IsLocalHom (Subring.inclusion hLV.1) := hLV.2
    have hnonunitV :
        ¬ IsUnit (Subring.inclusion hLV.1 (e ⟨x, ValuationSubring.nonunits_subset hx⟩)) :=
      fun hu ↦ hnonunitS (isUnit_of_map_unit (Subring.inclusion hLV.1) _ hu)
    have hmaxV :
        (⟨algebraMap F K x,
          hLV.1 (show algebraMap F K x ∈ S from
            ⟨x, ValuationSubring.nonunits_subset hx, rfl⟩)⟩ : V) ∈
          IsLocalRing.maximalIdeal V :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnonunitV
    exact ValuationSubring.mem_nonunits_comap.mpr
      (ValuationSubring.coe_mem_nonunits_iff.mpr hmaxV)

/-- If a valuation subring `V` on a finite extension `K` of `FractionRing (MvPolynomial (Fin d) k)`
restricts to `(lexFlagValFrac k d).valuationSubring` and induces the same order on
`FractionRing (MvPolynomial (Fin d) k)`, then its residue field is finite-dimensional over `k`. -/
theorem finiteDimensional_residueField_extension (k : Type u) [Field k] (d : ℕ)
    (K : Type u) [Field K] [Algebra k K]
    [Algebra (FractionRing (MvPolynomial (Fin d) k)) K]
    [IsScalarTower k (FractionRing (MvPolynomial (Fin d) k)) K]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin d) k)) K]
    (V : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ V)
    (hVcomap : V.comap (algebraMap (FractionRing (MvPolynomial (Fin d) k)) K) =
      (lexFlagValFrac k d).valuationSubring)
    (hval_le_iff : ∀ x y : FractionRing (MvPolynomial (Fin d) k),
      lexFlagValFrac k d x ≤ lexFlagValFrac k d y ↔
        algebraValuationOfValuationSubring V hk (algebraMap _ K x) ≤
          algebraValuationOfValuationSubring V hk (algebraMap _ K y)) :
    FiniteDimensional k
      (IsLocalRing.ResidueField (algebraValuationOfValuationSubring V hk).valuationSubring) := by
  classical
  let R := MvPolynomial (Fin d) k
  let F := FractionRing R
  let v₀ := lexFlagValFrac k d
  let V₀ : ValuationSubring F := v₀.valuationSubring
  let v := algebraValuationOfValuationSubring V hk
  have hv_subring : v.valuationSubring = V :=
    valuationSubring_algebraValuationOfValuationSubring V hk
  have hval_eq_iff : ∀ x y : F, v₀ x = v₀ y ↔ v (algebraMap F K x) = v (algebraMap F K y) :=
    fun x y ↦ by rw [le_antisymm_iff, le_antisymm_iff, hval_le_iff, hval_le_iff]
  have hVv_comap : v.valuationSubring.comap (algebraMap F K) = V₀ := by
    rw [hv_subring, hVcomap]
  have hbound : ∀ (s : Finset (IsLocalRing.ResidueField v.valuationSubring))
      (f : s → IsLocalRing.ResidueField v.valuationSubring),
      LinearIndependent k f → s.card ≤ Module.finrank F K := by
    intro s f hf
    have hex_lift : ∀ i : s, ∃ a : v.valuationSubring, IsLocalRing.residue _ a = f i :=
      fun i ↦ IsLocalRing.residue_surjective (f i)
    choose a ha using hex_lift
    have hliF : LinearIndependent F (fun i : s ↦ (a i : K)) := by
      refine linearIndependent_iff'.mpr fun t c hsum i hit ↦ by_contradiction fun hci ↦ ?_
      obtain ⟨j, hjt, hcj, hdiv⟩ :=
        ValuationSubring.exists_ne_zero_and_div_mem V₀ (s := t) (g := c) ⟨i, hit, hci⟩
      let d_coeff : s → V₀ := fun l ↦
        if hl : l ∈ t then ⟨c l / c j, hdiv l hl⟩ else 0
      have hsum' : ∑ l ∈ t, algebraMap F K (d_coeff l : F) * (a l : K) = 0 := by
        have h1 : (algebraMap F K (c j))⁻¹ * (∑ l ∈ t, c l • (a l : K)) = 0 := by
          rw [hsum, mul_zero]
        rw [Finset.mul_sum] at h1
        refine h1.symm.trans (Finset.sum_congr rfl fun l hl ↦ ?_) |>.symm
        simp only [d_coeff, hl, ↓reduceDIte, Algebra.smul_def, div_eq_inv_mul, map_mul, map_inv₀]
        ring
      have hex_k : ∀ l : s, ∃ lam : k,
          0 < v₀ ((d_coeff l : F) - algebraMap k F lam) :=
        fun l ↦ lexFlagValFrac_exists_sub_gt_zero k d (d_coeff l).2
      choose lam hlam using hex_k
      have hlam_j : lam j = 1 := by
        have hdj : (d_coeff j : F) = 1 := by simp [d_coeff, hjt, div_self hcj]
        have hgt := hlam j
        rw [hdj] at hgt
        by_contra hne
        have h1sub : (1 : k) - lam j ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        have hval0 : v₀ ((1 : F) - algebraMap k F (lam j)) = 0 := by
          rw [← map_one (algebraMap k F), ← map_sub]
          exact v₀.map_algebraMap_of_ne_zero h1sub
        rw [hval0] at hgt
        exact lt_irrefl _ hgt
      have hmem_term : ∀ l : s, algebraMap F K (d_coeff l : F) ∈ v.valuationSubring := fun l ↦ by
        rw [← ValuationSubring.mem_comap, hVv_comap]
        exact (d_coeff l).2
      have hsum_mem : ∑ l ∈ t, algebraMap F K (d_coeff l : F) * (a l : K) ∈
          v.valuationSubring :=
        v.valuationSubring.toSubring.sum_mem fun l _ ↦
          v.valuationSubring.toSubring.mul_mem (hmem_term l) (a l).2
      have hsumV : (⟨∑ l ∈ t, algebraMap F K (d_coeff l : F) * (a l : K), hsum_mem⟩ :
          v.valuationSubring) = 0 := Subtype.ext hsum'
      have hres0 := congrArg (IsLocalRing.residue v.valuationSubring) hsumV
      rw [map_zero] at hres0
      have hres_sum : IsLocalRing.residue v.valuationSubring
          ⟨∑ l ∈ t, algebraMap F K (d_coeff l : F) * (a l : K), hsum_mem⟩ =
          ∑ l ∈ t, lam l • f l := by
        have hcoe : (⟨∑ l ∈ t, algebraMap F K (d_coeff l : F) * (a l : K), hsum_mem⟩ :
            v.valuationSubring) =
            ∑ l ∈ t, (⟨algebraMap F K (d_coeff l : F), hmem_term l⟩ :
              v.valuationSubring) * a l := by
          ext; simp
        rw [hcoe, map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_mul, ha l]
        have hd_eq : IsLocalRing.residue v.valuationSubring
            ⟨algebraMap F K (d_coeff l : F), hmem_term l⟩ =
            algebraMap k (IsLocalRing.ResidueField v.valuationSubring) (lam l) := by
          apply sub_eq_zero.mp
          have hlam_mem : algebraMap k F (lam l) ∈ V₀ := by
            change algebraMap k F (lam l) ∈ v₀.valuationSubring
            rw [v₀.mem_valuationSubring_iff]
            by_cases h0 : lam l = 0
            · simp [h0]
            · rw [v₀.map_algebraMap_of_ne_zero h0]
          have hdiff_mem : algebraMap F K ((d_coeff l : F) - algebraMap k F (lam l)) ∈
              v.valuationSubring := by
            rw [← ValuationSubring.mem_comap, hVv_comap]
            exact V₀.toSubring.sub_mem (d_coeff l).2 hlam_mem
          have hsub_eq : (⟨algebraMap F K (d_coeff l : F), hmem_term l⟩ : v.valuationSubring) -
              algebraMap k v.valuationSubring (lam l) =
              ⟨algebraMap F K ((d_coeff l : F) - algebraMap k F (lam l)), hdiff_mem⟩ := by
            apply Subtype.ext
            change algebraMap F K (d_coeff l : F) - algebraMap k K (lam l) =
              algebraMap F K ((d_coeff l : F) - algebraMap k F (lam l))
            rw [map_sub, IsScalarTower.algebraMap_apply k F K]
          rw [IsScalarTower.algebraMap_apply k v.valuationSubring
              (IsLocalRing.ResidueField v.valuationSubring),
            IsLocalRing.ResidueField.algebraMap_eq, ← map_sub, hsub_eq,
            IsLocalRing.residue_eq_zero_iff]
          have hgt0 : (0 : WithTop (ValGroup V)) <
              v (algebraMap F K ((d_coeff l : F) - algebraMap k F (lam l))) := by
            have hle := (hval_le_iff 1 ((d_coeff l : F) - algebraMap k F (lam l))).mp
              (v₀.map_one.symm ▸ (hlam l).le)
            have hne : v (algebraMap F K 1) ≠
                v (algebraMap F K ((d_coeff l : F) - algebraMap k F (lam l))) := fun heq ↦
              (hlam l).ne (v₀.map_one.symm.trans ((hval_eq_iff _ _).mpr heq))
            rw [map_one, v.map_one] at hle hne
            exact lt_of_le_of_ne hle hne
          exact v.mem_maximalIdeal_valuationSubring_iff.mpr hgt0
        rw [hd_eq, Algebra.smul_def]
      rw [hres_sum] at hres0
      have h0 := linearIndependent_iff'.mp hf t lam hres0 j hjt
      exact one_ne_zero (hlam_j.symm.trans h0)
    simpa only [Fintype.card_coe] using hliF.fintype_card_le_finrank
  by_contra hnot
  have hinf : ¬ Module.Finite k (IsLocalRing.ResidueField v.valuationSubring) := hnot
  have hex_li : ∀ n : ℕ, ∃ s : Finset (IsLocalRing.ResidueField v.valuationSubring),
      s.card = n ∧ LinearIndependent k (fun x : s ↦ x.1) := by
    intro n
    induction n with
    | zero => exact ⟨∅, rfl, linearIndependent_empty_type⟩
    | succ m ih =>
      obtain ⟨s, hcard, hli⟩ := ih
      have hne_top :
          Submodule.span k (s : Set (IsLocalRing.ResidueField v.valuationSubring)) ≠ ⊤ :=
        fun htop ↦ hinf ((Module.finite_def (R := k)
          (M := IsLocalRing.ResidueField v.valuationSubring)).mpr ⟨s, htop⟩)
      obtain ⟨y, hy⟩ : ∃ y : IsLocalRing.ResidueField v.valuationSubring,
          y ∉ Submodule.span k (s : Set (IsLocalRing.ResidueField v.valuationSubring)) := by
        by_contra hall
        push Not at hall
        exact hne_top (eq_top_iff.mpr fun z _ ↦ hall z)
      have hys : y ∉ s := fun hmem ↦ hy (Submodule.subset_span hmem)
      refine ⟨insert y s, by rw [Finset.card_insert_of_notMem hys, hcard], ?_⟩
      refine linearIndependent_iff'.mpr fun t c hsum i hit ↦ ?_
      let ySub : (insert y s : Finset _) := ⟨y, Finset.mem_insert_self y s⟩
      have hcy_of_mem : ySub ∈ t → c ySub = 0 := fun hyin ↦ by
        by_contra hcy0
        have hy_eq : y = -(c ySub)⁻¹ • ∑ z ∈ t.erase ySub, c z • z.1 := by
          have hsplit := Finset.add_sum_erase t (fun z ↦ c z • z.1) hyin
          rw [hsum] at hsplit
          have h1 : c ySub • y = -(∑ z ∈ t.erase ySub, c z • z.1) :=
            eq_neg_of_add_eq_zero_left hsplit
          calc y = (c ySub)⁻¹ • (c ySub • y) := by rw [inv_smul_smul₀ hcy0]
            _ = (c ySub)⁻¹ • (-(∑ z ∈ t.erase ySub, c z • z.1)) := by rw [h1]
            _ = -(c ySub)⁻¹ • ∑ z ∈ t.erase ySub, c z • z.1 := by rw [smul_neg, neg_smul]
        apply hy
        rw [hy_eq]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun z hz ↦ ?_)
        have hzne : z ≠ ySub := (Finset.mem_erase.mp hz).1
        have hzs : (z : IsLocalRing.ResidueField v.valuationSubring) ∈ s := by
          rcases Finset.mem_insert.mp z.2 with heq | hmem
          · exact absurd (Subtype.ext heq) hzne
          · exact hmem
        exact Submodule.smul_mem _ _ (Submodule.subset_span hzs)
      by_cases hi : i = ySub
      · rw [hi]; exact hcy_of_mem (hi ▸ hit)
      · let t' := t.erase ySub
        have hsum' : ∑ z ∈ t', c z • z.1 = 0 := by
          by_cases hyin : ySub ∈ t
          · have hsplit := Finset.add_sum_erase t (fun z ↦ c z • z.1) hyin
            rw [hcy_of_mem hyin, zero_smul, zero_add] at hsplit
            exact hsplit.trans hsum
          · rwa [show t' = t from Finset.erase_eq_of_notMem hyin]
        let emb : s → (insert y s : Finset _) := fun x ↦ ⟨x.1, Finset.mem_insert_of_mem x.2⟩
        let tS : Finset s := Finset.univ.filter (fun x : s ↦ emb x ∈ t')
        have hsumS :
            ∑ x ∈ tS, c (emb x) • x.1 = 0 := by
          have hbij : ∑ x ∈ tS, c (emb x) • x.1 = ∑ z ∈ t', c z • z.1 := by
            refine Finset.sum_nbij emb (fun x hx ↦ (Finset.mem_filter.mp hx).2)
              (fun x₁ _ x₂ _ h ↦ Subtype.ext (congrArg (fun z : (insert y s : Finset _) ↦ z.1) h))
              ?_ (fun _ _ ↦ rfl)
            intro z hz
            have hzne : z ≠ ySub := (Finset.mem_erase.mp hz).1
            have hzs : (z : IsLocalRing.ResidueField v.valuationSubring) ∈ s := by
              rcases Finset.mem_insert.mp z.2 with heq | hmem
              · exact absurd (Subtype.ext heq) hzne
              · exact hmem
            refine ⟨⟨z.1, hzs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
            convert hz using 1
          exact hbij.trans hsum'
        have his : (i : IsLocalRing.ResidueField v.valuationSubring) ∈ s := by
          rcases Finset.mem_insert.mp i.2 with heq | hmem
          · exact absurd (Subtype.ext heq) hi
          · exact hmem
        have hiS : (⟨i.1, his⟩ : s) ∈ tS := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have : emb ⟨i.1, his⟩ = i := Subtype.ext rfl
          rw [this]
          exact Finset.mem_erase.mpr ⟨hi, hit⟩
        have h0 := linearIndependent_iff'.mp hli tS (fun x ↦ c (emb x)) hsumS ⟨i.1, his⟩ hiS
        have heq : emb ⟨i.1, his⟩ = i := Subtype.ext rfl
        rwa [heq] at h0
  obtain ⟨s, hcard, hli⟩ := hex_li (Module.finrank F K + 1)
  have hle := hbound s (fun x : s ↦ x.1) hli
  omega

end ExtensionBasic

end AlgebraicGeometry.CutkoskyProof
