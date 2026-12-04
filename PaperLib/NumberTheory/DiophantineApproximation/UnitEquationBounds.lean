module

public import PaperLib.NumberTheory.DiophantineApproximation.SUnitEquation
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

import PaperLib.Meta.Megatheorem
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.NumberTheory.NumberField.Units.SUnit.FundamentalSystem

/-!
# Rational-Rank Bridges and Quantitative Unit-Equation Cardinality Bounds

This module develops the (under standard Lean axioms) algebraic bridges linking
`Subgroup.HasMulRankLe`, rationalized
vector-space dimension `Module.finrank ℚ (ℚ ⊗[ℤ] Additive G)`, number-field `S`-unit ranks, and
projective dehomogenization, and derives quantitative cardinality bounds from
`TauCeti.evertseSchlickeweiSchmidt_unitEquation_bound`.

## Main declarations

- `Subgroup.hasMulRankLe_top_iff`, `Subgroup.HasMulRankLe.top_of_mulEquiv`:
  invariance of `Subgroup.HasMulRankLe` under passing to `⊤ : Subgroup G` and multiplicative
  equivalences.
- `Subgroup.finite_ratTensor_of_hasMulRankLe`, `Subgroup.finrank_ratTensor_le_of_hasMulRankLe`,
  `Subgroup.hasMulRankLe_of_finrank_ratTensor_le`,
  `Subgroup.hasMulRankLe_iff_finite_and_finrank_ratTensor_le`: proved under standard Lean axioms,
  exact equivalence between
  `G.HasMulRankLe r` and `Module.Finite ℚ (ℚ ⊗[ℤ] Additive G) ∧ finrank ℚ (ℚ ⊗[ℤ] Additive G) ≤ r`.
- `Subgroup.HasMulRankLe.sUnits_numberField`, `Subgroup.HasMulRankLe.units_numberField`,
  `Subgroup.HasMulRankLe.top_units_ringOfIntegers`, `Subgroup.HasMulRankLe.top_units_sInteger`,
  `TauCeti.NumberField.units_rank_add_eq`, `TauCeti.NumberField.finrank_ratTensor_sUnits`: proved in
  standard Lean axioms, multiplicative and rationalized rank formulas for number-field units
  and `S`-units.
- `TauCeti.projectivization_mk_eq_mk_iff_exists_mem_subgroup`,
  `TauCeti.projectivizationNondegenerateHomogeneousEquiv`,
  `TauCeti.nondegenerateSolutionUnitsSIntegerEquiv`: proved under standard Lean axioms,
  identification of projective
  nondegenerate homogeneous solutions in `G^(n + 1)` with diagonal-`G`-scaling classes and
  inhomogeneous nondegenerate solutions in `G^n`, and of `S`-unit solutions in `(S.integer K)ˣ`
  with solutions in `S.unit K`.
- `TauCeti.evertseSchlickeweiSchmidt_unitEquation_bound_fintype`,
  `TauCeti.evertseSchlickeweiSchmidt_of_ratTensor_finrank`,
  `TauCeti.evertseSchlickeweiSchmidt_of_ratTensor_finrank_fintype`,
  `TauCeti.NumberField.ncard_nondegenerateSolution_sUnits_le`,
  `TauCeti.NumberField.ncard_nondegenerateSolution_units_sInteger_le`,
  `TauCeti.NumberField.ncard_nondegenerateSolution_units_ringOfIntegers_le`,
  `TauCeti.ncard_projectivization_nondegenerateHomogeneousSolution_le`,
  `TauCeti.ncard_projectivization_nondegenerateHomogeneousSolution_of_ratTensor`,
  `TauCeti.NumberField.ncard_projectivization_nondegenerateHomogeneousSolution_sUnits_le`:
  uniform quantitative cardinality bounds for finite index types,
  rationalized finite-rank subgroups, number-field `S`-unit equations, and projective homogeneous
  unit equations.
-/

public section

open IsDedekindDomain NumberField
open scoped NumberField TensorProduct

/-! ### standard Lean axioms Multiplicative Rank and Rational Tensor Bridges -/

namespace Subgroup

section TopEquiv

/-- A subgroup `G ≤ M` has multiplicative rank at most `r` if and only if `⊤ : Subgroup G` has
multiplicative rank at most `r`. -/
theorem hasMulRankLe_top_iff {M : Type*} [Group M] {G : Subgroup M} {r : ℕ} :
    (⊤ : Subgroup G).HasMulRankLe r ↔ G.HasMulRankLe r := by
  classical
  constructor
  · intro htop
    have hmap := htop.map G.subtype
    have htop_eq : (⊤ : Subgroup G).map G.subtype = G := by
      ext x
      simp
    rwa [htop_eq] at hmap
  · rintro ⟨S, hSG, hScard, hS⟩
    let S' : Finset G := S.attach.image fun s ↦ ⟨s.1, hSG s.2⟩
    refine ⟨S', Set.subset_univ _,
      Finset.card_image_le.trans (by simpa using hScard), fun g _ ↦ ?_⟩
    obtain ⟨k, hk_pos, hgk⟩ := hS g.1 g.2
    refine ⟨k, hk_pos, ?_⟩
    have hmem : (g ^ k : G).1 ∈ closure (S : Set M) := by simpa using hgk
    have hcl_le : closure (S : Set M) ≤ G := (closure_le G).mpr hSG
    have hsub : ∀ m ∈ closure (S : Set M),
        ∀ (hm : m ∈ G), (⟨m, hm⟩ : G) ∈ closure (S' : Set G) := by
      intro m hm
      refine closure_induction
        (fun s hs _ ↦ subset_closure (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)))
        (fun _ ↦ one_mem _)
        (fun a b ha hb iha ihb _ ↦ mul_mem (iha (hcl_le ha)) (ihb (hcl_le hb)))
        (fun a ha iha _ ↦ inv_mem (iha (hcl_le ha)))
        hm
    exact hsub (g ^ k).1 hmem (g ^ k).2

/-- A multiplicative isomorphism `e : M ≃* N` transfers `HasMulRankLe` on `⊤`. -/
theorem HasMulRankLe.top_of_mulEquiv {M N : Type*} [Group M] [Group N] {r : ℕ}
    (e : M ≃* N) (hM : (⊤ : Subgroup M).HasMulRankLe r) :
    (⊤ : Subgroup N).HasMulRankLe r := by
  have hmap := hM.map e.toMonoidHom
  have htop : (⊤ : Subgroup M).map e.toMonoidHom = ⊤ := by
    rw [eq_top_iff]
    intro y _
    exact ⟨e.symm y, trivial, e.apply_symm_apply y⟩
  rwa [htop] at hmap

end TopEquiv

section RatTensorBridge

private theorem exists_pos_nsmul_eq_zero_of_one_tmul_eq_zero {A : Type*} [AddCommGroup A]
    {a : A} (h : (1 : ℚ) ⊗ₜ[ℤ] a = 0) :
    ∃ n : ℕ, 0 < n ∧ n • a = 0 := by
  have hmk : TensorProduct.mk ℤ ℚ A 1 a = TensorProduct.mk ℤ ℚ A 1 0 := by
    simpa [TensorProduct.mk_apply] using h
  obtain ⟨c, hc⟩ :=
    (IsLocalizedModule.eq_iff_exists (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ A 1)).mp hmk
  rw [smul_zero] at hc
  have hc0 : (c : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
  refine ⟨(c : ℤ).natAbs, Int.natAbs_pos.mpr hc0, ?_⟩
  rcases Int.natAbs_eq (c : ℤ) with hpos | hneg
  · have hcast : ((c : ℤ).natAbs : ℤ) • a = 0 := by rwa [← hpos]
    simpa [natCast_zsmul] using hcast
  · have hcast : (-((c : ℤ).natAbs : ℤ)) • a = 0 := by rwa [← hneg]
    rw [neg_smul, neg_eq_zero] at hcast
    simpa [natCast_zsmul] using hcast

private theorem span_ratTensor_of_hasMulRankLe {M : Type*} [CommGroup M] {G : Subgroup M}
    {r : ℕ} (hG : G.HasMulRankLe r) :
    ∃ T : Finset (ℚ ⊗[ℤ] Additive G), T.card ≤ r ∧
      Submodule.span ℚ (T : Set (ℚ ⊗[ℤ] Additive G)) = ⊤ := by
  classical
  obtain ⟨S, hSG, hScard, hS⟩ := hG
  let T : Finset (ℚ ⊗[ℤ] Additive G) :=
    S.attach.image fun s ↦ (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (⟨s.1, hSG s.2⟩ : G)
  refine ⟨T, Finset.card_image_le.trans (by simpa using hScard), ?_⟩
  rw [eq_top_iff]
  intro z _
  refine TensorProduct.inductionOn z (fun q a ↦ ?_) (fun _ _ hx hy ↦ add_mem hx hy)
  let g : G := Additive.toMul a
  obtain ⟨k, hk_pos, hgk⟩ := hS g.1 g.2
  have hcl_le : closure (S : Set M) ≤ G := (closure_le G).mpr hSG
  have hcl_mem : ∀ m ∈ closure (S : Set M), ∀ (hm : m ∈ G),
      (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (⟨m, hm⟩ : G) ∈
        Submodule.span ℚ (T : Set (ℚ ⊗[ℤ] Additive G)) := by
    intro m hm
    refine closure_induction
      (fun s hs _ ↦ Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)))
      (fun _ ↦ by
        change (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (1 : G) ∈ _
        simp)
      (fun x y hx hy ihx ihy hxy ↦ by
        have hxG : x ∈ G := hcl_le hx
        have hyG : y ∈ G := hcl_le hy
        have hadd : (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (⟨x * y, hxy⟩ : G) =
            (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (⟨x, hxG⟩ : G) +
              (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (⟨y, hyG⟩ : G) := by
          rw [← TensorProduct.tmul_add]
          rfl
        rw [hadd]
        exact add_mem (ihx hxG) (ihy hyG))
      (fun x hx ihx hx' ↦ by
        have hxG : x ∈ G := hcl_le hx
        have hneg : (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (⟨x⁻¹, hx'⟩ : G) =
            -((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (⟨x, hxG⟩ : G)) := by
          rw [← TensorProduct.tmul_neg]
          rfl
        rw [hneg]
        exact neg_mem (ihx hxG))
      hm
  have hpow_mem : (1 : ℚ) ⊗ₜ[ℤ] (k • a) ∈ Submodule.span ℚ (T : Set (ℚ ⊗[ℤ] Additive G)) := by
    have hpow : k • a = Additive.ofMul (⟨g.1 ^ k, (g ^ k).2⟩ : G) := by
      have h1 : Additive.ofMul (g ^ k) = k • Additive.ofMul g := ofMul_pow k g
      have h2 : (⟨g.1 ^ k, (g ^ k).2⟩ : G) = g ^ k := Subtype.ext rfl
      rw [h2, h1]
      rfl
    rw [hpow]
    exact hcl_mem (g.1 ^ k) hgk (g ^ k).2
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hscale : q ⊗ₜ[ℤ] a = (q / (k : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] (k • a)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← natCast_zsmul,
      ← TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ q hk0]
  rw [hscale]
  exact Submodule.smul_mem _ _ hpow_mem

/-- If `G ≤ M` has multiplicative rank at most `r` in a commutative group `M`, then
`ℚ ⊗[ℤ] Additive G` is finite-dimensional over `ℚ`. -/
theorem finite_ratTensor_of_hasMulRankLe {M : Type*} [CommGroup M] {G : Subgroup M} {r : ℕ}
    (hG : G.HasMulRankLe r) :
    Module.Finite ℚ (ℚ ⊗[ℤ] Additive G) := by
  obtain ⟨T, -, hspan⟩ := span_ratTensor_of_hasMulRankLe hG
  exact Module.Finite.of_fg_top ⟨T, hspan⟩

/-- If `G ≤ M` has multiplicative rank at most `r` in a commutative group `M`, then
`Module.finrank ℚ (ℚ ⊗[ℤ] Additive G) ≤ r`. -/
theorem finrank_ratTensor_le_of_hasMulRankLe {M : Type*} [CommGroup M] {G : Subgroup M} {r : ℕ}
    (hG : G.HasMulRankLe r) :
    Module.finrank ℚ (ℚ ⊗[ℤ] Additive G) ≤ r := by
  obtain ⟨T, hTcard, hspan⟩ := span_ratTensor_of_hasMulRankLe hG
  have : Module.Finite ℚ (ℚ ⊗[ℤ] Additive G) := Module.Finite.of_fg_top ⟨T, hspan⟩
  have hle : Module.finrank ℚ (ℚ ⊗[ℤ] Additive G) ≤ T.card := by
    rw [← finrank_top ℚ (ℚ ⊗[ℤ] Additive G), ← hspan]
    simpa using finrank_span_le_card (R := ℚ) (T : Set (ℚ ⊗[ℤ] Additive G))
  exact hle.trans hTcard

/-- If `ℚ ⊗[ℤ] Additive G` is finite-dimensional over `ℚ` of dimension at most `r`, then
`G.HasMulRankLe r`. -/
theorem hasMulRankLe_of_finrank_ratTensor_le {M : Type*} [CommGroup M] {G : Subgroup M} {r : ℕ}
    [Module.Finite ℚ (ℚ ⊗[ℤ] Additive G)]
    (hr : Module.finrank ℚ (ℚ ⊗[ℤ] Additive G) ≤ r) :
    G.HasMulRankLe r := by
  classical
  let ι : Additive G → (ℚ ⊗[ℤ] Additive G) := fun a ↦ (1 : ℚ) ⊗ₜ[ℤ] a
  have hspan_range : Submodule.span ℚ (Set.range ι) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    refine TensorProduct.inductionOn z (fun q a ↦ ?_) (fun _ _ hx hy ↦ add_mem hx hy)
    have hq : q ⊗ₜ[ℤ] a = q • ι a := by
      simp [ι, TensorProduct.smul_tmul']
    rw [hq]
    exact Submodule.smul_mem _ q (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℚ (Set.range ι)
  rw [hspan_range] at hb_span
  let B : Module.Basis b ℚ (ℚ ⊗[ℤ] Additive G) :=
    Module.Basis.mk hb_li (by simpa [Subtype.range_coe] using hb_span.ge)
  have hb_fin : b.Finite := Module.Finite.finite_basis B
  let : Fintype b := hb_fin.fintype
  have hb_card : Fintype.card b = Module.finrank ℚ (ℚ ⊗[ℤ] Additive G) :=
    (Module.finrank_eq_card_basis B).symm
  choose pre hpre using fun v : b ↦ hb_sub v.2
  let S : Finset M := Finset.univ.image fun v : b ↦ ((Additive.toMul (pre v) : G) : M)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro m hm
    simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ,
      true_and] at hm
    obtain ⟨v, rfl⟩ := hm
    exact (Additive.toMul (pre v)).2
  · exact Finset.card_image_le.trans (by simpa [hb_card] using hr)
  · intro g hg
    let ag : Additive G := Additive.ofMul (⟨g, hg⟩ : G)
    let c : b → ℚ := fun v ↦ B.repr (ι ag) v
    have hrepr : ι ag = ∑ v : b, c v • (v : ℚ ⊗[ℤ] Additive G) := by
      simpa [c, B] using (B.sum_repr (ι ag)).symm
    let D : ℕ := ∏ v : b, (c v).den
    have hD_pos : 0 < D := Finset.prod_pos fun v _ ↦ (c v).pos
    let m : b → ℤ := fun v ↦ ((D / (c v).den : ℕ) : ℤ) * (c v).num
    have hDm : ∀ v : b, ((D : ℚ) * c v) = (m v : ℚ) := fun v ↦ by
      have hdvd : (c v).den ∣ D :=
        Finset.dvd_prod_of_mem (fun w : b ↦ (c w).den) (Finset.mem_univ v)
      have hden0 : ((c v).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c v).den_nz
      have hD_eq : (D : ℚ) = ((D / (c v).den : ℕ) : ℚ) * ((c v).den : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hdvd).symm
      calc (D : ℚ) * c v
        _ = ((D / (c v).den : ℕ) : ℚ) * ((c v).den : ℚ) * ((c v).num / (c v).den) := by
              rw [hD_eq, Rat.num_div_den]
        _ = ((D / (c v).den : ℕ) : ℚ) * (c v).num := by
              rw [mul_assoc, mul_div_cancel₀ _ hden0]
        _ = (m v : ℚ) := by
              dsimp only [m]
              push_cast
              rfl
    have htmul_eq : (1 : ℚ) ⊗ₜ[ℤ] (D • ag) = (1 : ℚ) ⊗ₜ[ℤ] (∑ v : b, m v • pre v) := by
      have hlhs : (1 : ℚ) ⊗ₜ[ℤ] (D • ag) = (D : ℚ) • ι ag := by
        rw [← natCast_zsmul, ← TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast, mul_one]
        simp [ι, TensorProduct.smul_tmul']
      have hrhs : (1 : ℚ) ⊗ₜ[ℤ] (∑ v : b, m v • pre v) =
          ∑ v : b, (m v : ℚ) • (v : ℚ ⊗[ℤ] Additive G) := by
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one, ← hpre v]
        simp [ι, TensorProduct.smul_tmul']
      rw [hlhs, hrhs, hrepr, Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [smul_smul, hDm v]
    have hdiff0 : (1 : ℚ) ⊗ₜ[ℤ] (D • ag - ∑ v : b, m v • pre v) = 0 := by
      rw [TensorProduct.tmul_sub, htmul_eq, sub_self]
    obtain ⟨n, hn_pos, hna⟩ := exists_pos_nsmul_eq_zero_of_one_tmul_eq_zero hdiff0
    rw [smul_sub, sub_eq_zero] at hna
    refine ⟨n * D, Nat.mul_pos hn_pos hD_pos, ?_⟩
    have hmul_G : (⟨g, hg⟩ : G) ^ (n * D) = ∏ v : b, Additive.toMul (pre v) ^ ((n : ℤ) * m v) := by
      apply Additive.ofMul.injective
      rw [ofMul_pow, mul_nsmul', ofMul_prod]
      change n • (D • ag) = ∑ v : b, Additive.ofMul (Additive.toMul (pre v) ^ ((n : ℤ) * m v))
      rw [hna, Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← natCast_zsmul, ← mul_zsmul, ofMul_zpow, ofMul_toMul]
    have hpow_M : g ^ (n * D) =
        ∏ v : b, ((Additive.toMul (pre v) : G) : M) ^ ((n : ℤ) * m v) := by
      have hval := congr_arg Subtype.val hmul_G
      simpa using hval
    rw [hpow_M]
    refine _root_.Subgroup.prod_mem _ fun v _ ↦ _root_.Subgroup.zpow_mem _ (subset_closure ?_) _
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)

/-- Exact characterization of `Subgroup.HasMulRankLe` in a commutative group: `G.HasMulRankLe r`
holds if and only if `ℚ ⊗[ℤ] Additive G` is finite-dimensional over `ℚ` of dimension at most
`r`. -/
theorem hasMulRankLe_iff_finite_and_finrank_ratTensor_le {M : Type*} [CommGroup M]
    {G : Subgroup M} {r : ℕ} :
    G.HasMulRankLe r ↔
      Module.Finite ℚ (ℚ ⊗[ℤ] Additive G) ∧ Module.finrank ℚ (ℚ ⊗[ℤ] Additive G) ≤ r :=
  ⟨fun hG ↦ ⟨finite_ratTensor_of_hasMulRankLe hG, finrank_ratTensor_le_of_hasMulRankLe hG⟩,
    fun ⟨hfin, hr⟩ ↦ @hasMulRankLe_of_finrank_ratTensor_le _ _ _ _ hfin hr⟩

end RatTensorBridge

/-! ### standard Lean axioms Number-Field Unit and `S`-Unit Rank -/

section NumberFieldSUnitRank

/-- For any number field `K` and finite set `S : Finset (HeightOneSpectrum (𝓞 K))`, the `S`-unit
subgroup `S.unit K ≤ Kˣ` has multiplicative rank at most `NumberField.Units.rank K + S.card`. -/
theorem HasMulRankLe.sUnits_numberField (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ((S : Set (HeightOneSpectrum (𝓞 K))).unit K).HasMulRankLe
      (NumberField.Units.rank K + S.card) := by
  classical
  let S' : Set (HeightOneSpectrum (𝓞 K)) := (S : Set (HeightOneSpectrum (𝓞 K)))
  let f := TauCeti.NumberField.SUnit.fundSystem (K := K) S'
  let T : Finset Kˣ := Finset.univ.image fun i ↦ ((f i : S'.unit K) : Kˣ)
  have hcardS' : Nat.card S' = S.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  refine ⟨T, ?_, ?_, ?_⟩
  · intro x hx
    simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ,
      true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (f i).2
  · exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin, hcardS'])
  · intro g hg
    obtain ⟨⟨ζ, e⟩, hdecomp, -⟩ :=
      TauCeti.NumberField.SUnit.exist_unique_eq_mul_prod (K := K) S' ⟨g, hg⟩
    obtain ⟨k, hk_pos, hζk⟩ := isOfFinOrder_iff_pow_eq_one.mp ζ.2
    refine ⟨k, hk_pos, ?_⟩
    have hpow : (⟨g, hg⟩ : S'.unit K) ^ k = ∏ i, f i ^ (e i * (k : ℤ)) := by
      calc (⟨g, hg⟩ : S'.unit K) ^ k
        _ = ((ζ : S'.unit K) * ∏ i, f i ^ e i) ^ k := by rw [hdecomp]
        _ = (ζ : S'.unit K) ^ k * (∏ i, f i ^ e i) ^ k := mul_pow _ _ k
        _ = ∏ i, (f i ^ e i) ^ k := by rw [hζk, one_mul, Finset.prod_pow]
        _ = ∏ i, f i ^ (e i * (k : ℤ)) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [← zpow_natCast, ← zpow_mul]
    have hpow_K : g ^ k = ∏ i, ((f i : S'.unit K) : Kˣ) ^ (e i * (k : ℤ)) := by
      have hval := congr_arg Subtype.val hpow
      simpa using hval
    rw [hpow_K]
    refine _root_.Subgroup.prod_mem _ fun i _ ↦ _root_.Subgroup.zpow_mem _ (subset_closure ?_) _
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- For any number field `K`, the `∅`-unit subgroup `(∅ : Set _).unit K ≤ Kˣ` has multiplicative
rank at most `NumberField.Units.rank K`. -/
theorem HasMulRankLe.units_numberField (K : Type*) [Field K] [NumberField K] :
    ((∅ : Set (HeightOneSpectrum (𝓞 K))).unit K).HasMulRankLe (NumberField.Units.rank K) := by
  simpa using HasMulRankLe.sUnits_numberField K ∅

/-- For any number field `K`, the full unit group `(⊤ : Subgroup (𝓞 K)ˣ)` has multiplicative rank
at most `NumberField.Units.rank K`. -/
theorem HasMulRankLe.top_units_ringOfIntegers (K : Type*) [Field K] [NumberField K] :
    (⊤ : Subgroup (𝓞 K)ˣ).HasMulRankLe (NumberField.Units.rank K) := by
  have htop : (⊤ : Subgroup ((∅ : Set (HeightOneSpectrum (𝓞 K))).unit K)).HasMulRankLe
      (NumberField.Units.rank K) :=
    hasMulRankLe_top_iff.mpr (HasMulRankLe.units_numberField K)
  exact htop.top_of_mulEquiv (Set.unitEmptyEquivUnits K)

/-- For any number field `K` and finite set `S : Finset (HeightOneSpectrum (𝓞 K))`, the full unit
group `(⊤ : Subgroup ((S : Set _).integer K)ˣ)` has multiplicative rank at most
`NumberField.Units.rank K + S.card`. -/
theorem HasMulRankLe.top_units_sInteger (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (⊤ : Subgroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)ˣ).HasMulRankLe
      (NumberField.Units.rank K + S.card) := by
  have htop : (⊤ : Subgroup ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)).HasMulRankLe
      (NumberField.Units.rank K + S.card) :=
    hasMulRankLe_top_iff.mpr (HasMulRankLe.sUnits_numberField K S)
  exact htop.top_of_mulEquiv (Set.unitEquivUnitsInteger (S : Set (HeightOneSpectrum (𝓞 K))) K)

end NumberFieldSUnitRank

end Subgroup

namespace TauCeti

namespace NumberField

/-- Arithmetic identity expressing `NumberField.Units.rank K + m` in terms of the number of
infinite places `Fintype.card (NumberField.InfinitePlace K)`. -/
theorem units_rank_add_eq (K : Type*) [Field K] [NumberField K] (m : ℕ) :
    NumberField.Units.rank K + m = Fintype.card (NumberField.InfinitePlace K) + m - 1 := by
  have hpos : 0 < Fintype.card (NumberField.InfinitePlace K) := Fintype.card_pos
  rw [NumberField.Units.rank]
  omega

/-- Dirichlet's `S`-unit theorem in rationalized form: for any number field `K` and finite set
`S : Finset (HeightOneSpectrum (𝓞 K))`,
`Module.finrank ℚ (ℚ ⊗[ℤ] Additive (S.unit K)) = NumberField.Units.rank K + S.card`. -/
theorem finrank_ratTensor_sUnits (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Module.finrank ℚ (ℚ ⊗[ℤ] Additive ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) =
      NumberField.Units.rank K + S.card := by
  let S' : Set (HeightOneSpectrum (𝓞 K)) := (S : Set (HeightOneSpectrum (𝓞 K)))
  let T : Submodule ℤ (Additive (S'.unit K)) := Submodule.torsion ℤ (Additive (S'.unit K))
  let q : Additive (S'.unit K) →ₗ[ℤ] Additive (S'.unit K) ⧸ T := T.mkQ
  have hexact : Function.Exact T.subtype q := LinearMap.exact_subtype_mkQ T
  have hsurj : Function.Surjective q := Submodule.mkQ_surjective T
  have hexactQ := lTensor_exact ℚ hexact hsurj
  have htors0 : ∀ w : ℚ ⊗[ℤ] T, w = 0 := fun w ↦ by
    refine TensorProduct.inductionOn w (fun r t ↦ ?_)
      (fun _ _ hx hy ↦ by rw [hx, hy, add_zero])
    obtain ⟨c, hc⟩ := t.2
    have hc0 : (c : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
    have hcq0 : ((c : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc0
    have hct : (c : ℤ) • t = 0 := Subtype.ext (by simpa [Submonoid.smul_def] using hc)
    calc r ⊗ₜ[ℤ] t
      _ = ((r / ((c : ℤ) : ℚ)) * ((c : ℤ) : ℚ)) ⊗ₜ[ℤ] t := by rw [div_mul_cancel₀ _ hcq0]
      _ = ((c : ℤ) • (r / ((c : ℤ) : ℚ))) ⊗ₜ[ℤ] t := by rw [zsmul_eq_mul, mul_comm]
      _ = (r / ((c : ℤ) : ℚ)) ⊗ₜ[ℤ] ((c : ℤ) • t) := TensorProduct.smul_tmul (c : ℤ) _ _
      _ = 0 := by rw [hct, TensorProduct.tmul_zero]
  have hinjQ : Function.Injective (LinearMap.baseChange ℚ q) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨w, hw⟩ := (hexactQ z).mp hz
    rw [htors0 w, map_zero] at hw
    exact hw.symm
  let eQ := LinearEquiv.ofBijective (LinearMap.baseChange ℚ q)
    ⟨hinjQ, LinearMap.baseChange_surjective ℚ hsurj⟩
  let bQ := (TauCeti.NumberField.SUnit.basisModTorsion (K := K) S').baseChange ℚ
  have hcardS' : Nat.card S' = S.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [eQ.finrank_eq, Module.finrank_eq_card_basis bQ, Fintype.card_fin, hcardS']

end NumberField

/-! ### standard Lean axioms Projective Dehomogenization and `S`-Integer Unit Bijections -/

section StandardAxiomsBijections

/-- On tuples with all coordinates in a subgroup `G ≤ Fˣ`, equality in `Projectivization F (ι → F)`
coincides with diagonal `G`-scaling equivalence. -/
theorem projectivization_mk_eq_mk_iff_exists_mem_subgroup {F ι : Type*} [Field F] [Nonempty ι]
    {G : Subgroup Fˣ} {x₁ x₂ : ι → F} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (h₁ : ∀ i, ∃ u ∈ G, (u : F) = x₁ i) (h₂ : ∀ i, ∃ u ∈ G, (u : F) = x₂ i) :
    Projectivization.mk F x₁ hx₁ = Projectivization.mk F x₂ hx₂ ↔
      ∃ g ∈ G, ∀ i, (g : F) * x₂ i = x₁ i := by
  rw [Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨u₁, hu₁, hx₁₀⟩ := h₁ i₀
    obtain ⟨u₂, hu₂, hx₂₀⟩ := h₂ i₀
    have hc_eq : c = u₁ * u₂⁻¹ := by
      apply Units.ext
      have h0 : (c : F) * (u₂ : F) = (u₁ : F) := by
        simpa [Units.smul_def, hx₁₀, hx₂₀] using congrFun hc i₀
      rw [Units.val_mul, Units.val_inv_eq_inv_val]
      exact (eq_mul_inv_iff_mul_eq₀ u₂.ne_zero).mpr h0
    refine ⟨c, hc_eq ▸ G.mul_mem hu₁ (G.inv_mem hu₂), fun i ↦ ?_⟩
    simpa [Units.smul_def] using congrFun hc i
  · rintro ⟨g, -, hg⟩
    exact ⟨g, funext fun i ↦ by simpa [Units.smul_def] using hg i⟩

private theorem isNondegenerateHomogeneousSolution_finSucc_iff {F : Type*} [Field F] {n : ℕ}
    {a : Fin (n + 1) → F} (ha0 : a 0 ≠ 0) {x : Fin (n + 1) → F} (hx0 : x 0 ≠ 0) :
    IsNondegenerateHomogeneousSolution a x ↔
      IsNondegenerateSolution (fun j : Fin n ↦ -(a j.succ) / a 0) (fun j ↦ x j.succ / x 0) := by
  let e : Option (Fin n) ≃ Fin (n + 1) := (finSuccEquiv n).symm
  have hcomp : IsNondegenerateHomogeneousSolution a x ↔
      IsNondegenerateHomogeneousSolution (a ∘ e) (x ∘ e) :=
    (isNondegenerateHomogeneousSolution_comp_equiv_iff e).symm
  have hsmul1 : IsNondegenerateHomogeneousSolution (a ∘ e) (x ∘ e) ↔
      IsNondegenerateHomogeneousSolution ((-(a 0)⁻¹) • (a ∘ e)) (x ∘ e) :=
    (isNondegenerateHomogeneousSolution_smul_left_iff (neg_ne_zero.mpr (inv_ne_zero ha0))).symm
  have hsmul2 : IsNondegenerateHomogeneousSolution ((-(a 0)⁻¹) • (a ∘ e)) (x ∘ e) ↔
      IsNondegenerateHomogeneousSolution ((-(a 0)⁻¹) • (a ∘ e)) ((x 0)⁻¹ • (x ∘ e)) :=
    (isNondegenerateHomogeneousSolution_smul_iff (inv_ne_zero hx0)).symm
  rw [hcomp, hsmul1, hsmul2]
  have hα : ((-(a 0)⁻¹) • (a ∘ e)) none = -1 := by
    change -(a 0)⁻¹ * a 0 = -1
    rw [neg_mul, inv_mul_cancel₀ ha0]
  have hx : ((x 0)⁻¹ • (x ∘ e)) none = 1 := by
    change (x 0)⁻¹ * x 0 = 1
    exact inv_mul_cancel₀ hx0
  rw [isNondegenerateHomogeneousSolution_option_iff hα hx]
  have hα_some : ((-(a 0)⁻¹) • (a ∘ e)) ∘ some = fun j : Fin n ↦ -(a j.succ) / a 0 := by
    funext j
    change -(a 0)⁻¹ * a j.succ = -(a j.succ) / a 0
    ring
  have hx_some : ((x 0)⁻¹ • (x ∘ e)) ∘ some = fun j : Fin n ↦ x j.succ / x 0 := by
    funext j
    change (x 0)⁻¹ * x j.succ = x j.succ / x 0
    ring
  rw [hα_some, hx_some]

private theorem rep_div_eq_of_mk {F : Type*} [Field F] {n : ℕ} {x : Fin (n + 1) → F} (hx : x ≠ 0)
    (j : Fin n) :
    (Projectivization.mk F x hx).rep j.succ / (Projectivization.mk F x hx).rep 0 =
      x j.succ / x 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F x hx
  have h0 : (Projectivization.mk F x hx).rep 0 = (c : F) * x 0 := by
    simpa [Units.smul_def] using (congrFun hc 0).symm
  have hj : (Projectivization.mk F x hx).rep j.succ = (c : F) * x j.succ := by
    simpa [Units.smul_def] using (congrFun hc j.succ).symm
  rw [hj, h0, mul_div_mul_left _ _ c.ne_zero]

private theorem rep_div_ne_zero_of_mem_proj {F : Type*} [Field F] {G : Subgroup Fˣ} {n : ℕ}
    {a : Fin (n + 1) → F} {p : Projectivization F (Fin (n + 1) → F)}
    (hp : ∃ (x : Fin (n + 1) → F) (hx : x ≠ 0), p = Projectivization.mk F x hx ∧
      (∀ i, ∃ u ∈ G, (u : F) = x i) ∧ IsNondegenerateHomogeneousSolution a x) (j : Fin n) :
    p.rep j.succ / p.rep 0 ≠ 0 := by
  rcases hp with ⟨x, hx, rfl, hu, -⟩
  obtain ⟨u0, -, hu0⟩ := hu 0
  obtain ⟨uj, -, huj⟩ := hu j.succ
  rw [rep_div_eq_of_mk hx j, ← hu0, ← huj]
  exact div_ne_zero uj.ne_zero u0.ne_zero

private theorem mem_inhom_of_mem_proj {F : Type*} [Field F] {G : Subgroup Fˣ} {n : ℕ}
    {a : Fin (n + 1) → F} (ha0 : a 0 ≠ 0) {p : Projectivization F (Fin (n + 1) → F)}
    (hp : ∃ (x : Fin (n + 1) → F) (hx : x ≠ 0), p = Projectivization.mk F x hx ∧
      (∀ i, ∃ u ∈ G, (u : F) = x i) ∧ IsNondegenerateHomogeneousSolution a x) :
    (∀ j : Fin n,
      Units.mk0 (p.rep j.succ / p.rep 0) (rep_div_ne_zero_of_mem_proj hp j) ∈ G) ∧
      IsNondegenerateSolution (fun j : Fin n ↦ -(a j.succ) / a 0)
        (fun j ↦ ((Units.mk0 (p.rep j.succ / p.rep 0)
          (rep_div_ne_zero_of_mem_proj hp j) : Fˣ) : F)) := by
  rcases hp with ⟨x, hx, rfl, hu, hsol⟩
  obtain ⟨u0, hu0G, hu0⟩ := hu 0
  refine ⟨fun j ↦ ?_, ?_⟩
  · obtain ⟨uj, hujG, huj⟩ := hu j.succ
    have heq : Units.mk0 ((Projectivization.mk F x hx).rep j.succ /
        (Projectivization.mk F x hx).rep 0) (rep_div_ne_zero_of_mem_proj
          ⟨x, hx, rfl, hu, hsol⟩ j) = uj * u0⁻¹ := by
      apply Units.ext
      rw [Units.val_mk0, rep_div_eq_of_mk hx j, ← hu0, ← huj, Units.val_mul,
        Units.val_inv_eq_inv_val, div_eq_mul_inv]
    rw [heq]
    exact G.mul_mem hujG (G.inv_mem hu0G)
  · have hfun :
        (fun j : Fin n ↦ ((Units.mk0 ((Projectivization.mk F x hx).rep j.succ /
          (Projectivization.mk F x hx).rep 0)
          (rep_div_ne_zero_of_mem_proj ⟨x, hx, rfl, hu, hsol⟩ j) : Fˣ) : F)) =
        fun j ↦ x j.succ / x 0 := by
      funext j
      rw [Units.val_mk0, rep_div_eq_of_mk hx j]
    rw [hfun]
    exact (isNondegenerateHomogeneousSolution_finSucc_iff ha0 (hu0 ▸ u0.ne_zero)).mp hsol

private theorem cons_one_ne_zero {F : Type*} [Field F] {n : ℕ} (y : Fin n → Fˣ) :
    Fin.cons (α := fun _ ↦ F) (1 : F) (fun j ↦ (y j : F)) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h 0)

private theorem mem_proj_of_mem_inhom {F : Type*} [Field F] {G : Subgroup Fˣ} {n : ℕ}
    {a : Fin (n + 1) → F} (ha0 : a 0 ≠ 0) {y : Fin n → Fˣ}
    (hy : (∀ j, y j ∈ G) ∧
      IsNondegenerateSolution (fun j : Fin n ↦ -(a j.succ) / a 0) (fun j ↦ (y j : F))) :
    ∃ (x : Fin (n + 1) → F) (hx : x ≠ 0),
      Projectivization.mk F (Fin.cons (α := fun _ ↦ F) (1 : F) (fun j ↦ (y j : F)))
          (cons_one_ne_zero y) =
        Projectivization.mk F x hx ∧
      (∀ i, ∃ u ∈ G, (u : F) = x i) ∧
      IsNondegenerateHomogeneousSolution a x := by
  refine ⟨Fin.cons (α := fun _ ↦ F) (1 : F) (fun j ↦ (y j : F)), cons_one_ne_zero y, rfl,
    fun i ↦ ?_, ?_⟩
  · refine Fin.cases ⟨1, G.one_mem, rfl⟩ (fun j ↦ ⟨y j, hy.1 j, rfl⟩) i
  · refine (isNondegenerateHomogeneousSolution_finSucc_iff ha0 (by simp)).mpr ?_
    simpa using hy.2

/-- Under standard Lean axioms, bijection between projective classes in `Projectivization F (Fin
(n + 1) → F)`
represented by nondegenerate homogeneous solutions in `G^(n + 1)` (equivalently, diagonal
`G`-scaling equivalence classes) and nondegenerate inhomogeneous solutions in `G^n` of
`∑ j, (-a j.succ / a 0) * x j = 1`, for any `a : Fin (n + 1) → F` with `a 0 ≠ 0`. -/
noncomputable def projectivizationNondegenerateHomogeneousEquiv {F : Type*} [Field F]
    {G : Subgroup Fˣ} {n : ℕ} {a : Fin (n + 1) → F} (ha0 : a 0 ≠ 0) :
    {p : Projectivization F (Fin (n + 1) → F) |
      ∃ (x : Fin (n + 1) → F) (hx : x ≠ 0), p = Projectivization.mk F x hx ∧
        (∀ i, ∃ u ∈ G, (u : F) = x i) ∧
        IsNondegenerateHomogeneousSolution a x} ≃
      {x : Fin n → Fˣ |
        (∀ j, x j ∈ G) ∧
          IsNondegenerateSolution (fun j : Fin n ↦ -(a j.succ) / a 0) (fun j ↦ (x j : F))} where
  toFun p :=
    ⟨fun j ↦ Units.mk0 (p.1.rep j.succ / p.1.rep 0) (rep_div_ne_zero_of_mem_proj p.2 j),
      mem_inhom_of_mem_proj ha0 p.2⟩
  invFun y :=
    ⟨Projectivization.mk F (Fin.cons (α := fun _ ↦ F) (1 : F) (fun j ↦ (y.1 j : F)))
      (cons_one_ne_zero y.1),
      mem_proj_of_mem_inhom ha0 y.2⟩
  left_inv p := by
    refine Subtype.ext ?_
    rcases p with ⟨p, x, hx, rfl, hu, hsol⟩
    obtain ⟨u0, -, hu0⟩ := hu 0
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨u0⁻¹, funext fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [Units.smul_def, ← hu0]
    · simp only [Fin.cons_succ, Units.val_mk0, Pi.smul_apply, Units.smul_def,
        Units.val_inv_eq_inv_val, smul_eq_mul]
      rw [rep_div_eq_of_mk hx j, ← hu0, div_eq_inv_mul]
  right_inv y := by
    refine Subtype.ext (funext fun j ↦ Units.ext ?_)
    simpa [Units.val_mk0] using rep_div_eq_of_mk (cons_one_ne_zero y.1) j

/-- Evaluating `projectivizationNondegenerateHomogeneousEquiv` on a projective class `mk F x hx`
yields coordinate ratios `x j.succ / x 0`. -/
@[simp]
theorem projectivizationNondegenerateHomogeneousEquiv_mk_apply {F : Type*} [Field F]
    {G : Subgroup Fˣ} {n : ℕ} {a : Fin (n + 1) → F} (ha0 : a 0 ≠ 0) {x : Fin (n + 1) → F}
    (hx : x ≠ 0) (hp) (j : Fin n) :
    ((projectivizationNondegenerateHomogeneousEquiv (G := G) ha0
      ⟨Projectivization.mk F x hx, hp⟩).1 j : F) =
      x j.succ / x 0 := by
  exact rep_div_eq_of_mk hx j

/-- The inverse of `projectivizationNondegenerateHomogeneousEquiv` homogenizes `y` by prepending
coordinate `1`. -/
@[simp]
theorem projectivizationNondegenerateHomogeneousEquiv_symm_apply {F : Type*} [Field F]
    {G : Subgroup Fˣ} {n : ℕ} {a : Fin (n + 1) → F} (ha0 : a 0 ≠ 0)
    (y : {x : Fin n → Fˣ |
      (∀ j, x j ∈ G) ∧
        IsNondegenerateSolution (fun j : Fin n ↦ -(a j.succ) / a 0) (fun j ↦ (x j : F))}) :
    ((projectivizationNondegenerateHomogeneousEquiv (G := G) ha0).symm y).1 =
      Projectivization.mk F (Fin.cons (α := fun _ ↦ F) (1 : F) (fun j ↦ (y.1 j : F)))
        (fun h ↦ one_ne_zero (congrFun h 0)) := by
  rfl

/-- Under standard Lean axioms, bijection via `Set.unitEquivUnitsInteger` identifying
nondegenerate solutions in the
ring-unit carrier `ι → (S.integer K)ˣ` with nondegenerate solutions `x : ι → Kˣ` lying in
`S.unit K`. -/
noncomputable def nondegenerateSolutionUnitsSIntegerEquiv {R K ι : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Fintype ι]
    (S : Set (HeightOneSpectrum R)) (a : ι → K) :
    {x : ι → (S.integer K)ˣ |
      IsNondegenerateSolution a (fun i ↦ ((x i : S.integer K) : K))} ≃
      {x : ι → Kˣ |
        (∀ i, x i ∈ S.unit K) ∧ IsNondegenerateSolution a (fun i ↦ (x i : K))} where
  toFun x :=
    ⟨fun i ↦ ((S.unitEquivUnitsInteger K).symm (x.1 i) : Kˣ),
      ⟨fun i ↦ ((S.unitEquivUnitsInteger K).symm (x.1 i)).2, by
        have hval : (fun i ↦ (((S.unitEquivUnitsInteger K).symm (x.1 i) : Kˣ) : K)) =
            fun i ↦ ((x.1 i : S.integer K) : K) := funext fun i ↦ by simp
        change IsNondegenerateSolution a
          (fun i ↦ (((S.unitEquivUnitsInteger K).symm (x.1 i) : Kˣ) : K))
        rw [hval]
        exact x.2⟩⟩
  invFun y :=
    ⟨fun i ↦ S.unitEquivUnitsInteger K ⟨y.1 i, y.2.1 i⟩, by
      have hval : (fun i ↦ (((S.unitEquivUnitsInteger K ⟨y.1 i, y.2.1 i⟩ :
          (S.integer K)ˣ) : S.integer K) : K)) = fun i ↦ (y.1 i : K) := funext fun i ↦ by simp
      change IsNondegenerateSolution a
        (fun i ↦ (((S.unitEquivUnitsInteger K ⟨y.1 i, y.2.1 i⟩ :
          (S.integer K)ˣ) : S.integer K) : K))
      rw [hval]
      exact y.2.2⟩
  left_inv x := Subtype.ext (funext fun i ↦ Units.ext (Subtype.ext (by simp)))
  right_inv y := Subtype.ext (funext fun i ↦ by simp)

/-- Evaluating `nondegenerateSolutionUnitsSIntegerEquiv` coerces each unit of `S.integer K` to its
underlying element of `K`. -/
@[simp]
theorem nondegenerateSolutionUnitsSIntegerEquiv_apply {R K ι : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Fintype ι]
    (S : Set (HeightOneSpectrum R)) (a : ι → K)
    (x : {x : ι → (S.integer K)ˣ |
      IsNondegenerateSolution a (fun i ↦ ((x i : S.integer K) : K))}) (i : ι) :
    (((nondegenerateSolutionUnitsSIntegerEquiv S a x).1 i : Kˣ) : K) =
      ((x.1 i : S.integer K) : K) := by
  simp [nondegenerateSolutionUnitsSIntegerEquiv]

end StandardAxiomsBijections

/-! ### Quantitative Cardinality Bounds -/

section QuantitativeCorollaries

private theorem finite_and_ncard_le_of_equiv {α β : Type*} {s : Set α} {t : Set β} {B : ℝ}
    (e : s ≃ t) (ht : t.Finite ∧ (t.ncard : ℝ) ≤ B) :
    s.Finite ∧ (s.ncard : ℝ) ≤ B := by
  have : Finite t := ht.1.to_subtype
  have : Finite s := Finite.of_equiv t e.symm
  have hncard : s.ncard = t.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr e
  exact ⟨Set.toFinite s, hncard ▸ ht.2⟩

/-- Arbitrary finite-index (`[Fintype ι]`) form of the Evertse–Schlickewei–Schmidt quantitative
bound: for any characteristic-zero field `F`, any subgroup `G ≤ (ι → Fˣ)` with `G.HasMulRankLe r`,
and any `a : ι → F`, the set of nondegenerate solutions `x ∈ G` of `∑ i, a i * x i = 1` is finite
with cardinality at most `evertseSchlickeweiBound (Fintype.card ι) r`. -/
theorem evertseSchlickeweiSchmidt_unitEquation_bound_fintype {F ι : Type*} [Field F] [CharZero F]
    [Fintype ι] {r : ℕ} {G : Subgroup (ι → Fˣ)} (hG : G.HasMulRankLe r) (a : ι → F) :
    {x : ι → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.Finite ∧
      ({x : ι → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.ncard : ℝ) ≤
        evertseSchlickeweiBound (Fintype.card ι) r := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let eMul : (ι → Fˣ) ≃* (Fin (Fintype.card ι) → Fˣ) :=
    { toFun := fun x j ↦ x (e j)
      invFun := fun y i ↦ y (e.symm i)
      left_inv := fun x ↦ funext fun i ↦ by simp
      right_inv := fun y ↦ funext fun j ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  have hG' : (G.map eMul.toMonoidHom).HasMulRankLe r := hG.map eMul.toMonoidHom
  obtain ⟨hfin', hcard'⟩ := evertseSchlickeweiSchmidt_unitEquation_bound hG' (a ∘ e)
  have himg : eMul '' {x : ι → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))} =
      {y : Fin (Fintype.card ι) → Fˣ |
        y ∈ G.map eMul.toMonoidHom ∧ IsNondegenerateSolution (a ∘ e) (fun j ↦ (y j : F))} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxG, hxnd⟩, rfl⟩
      exact ⟨⟨x, hxG, rfl⟩, (isNondegenerateSolution_comp_equiv_iff e).mpr hxnd⟩
    · rintro ⟨⟨x, hxG, rfl⟩, hynd⟩
      exact ⟨x, ⟨hxG, (isNondegenerateSolution_comp_equiv_iff e).mp hynd⟩, rfl⟩
  rw [← himg] at hfin' hcard'
  rw [Set.ncard_image_of_injective _ eMul.injective] at hcard'
  exact ⟨Set.Finite.of_finite_image hfin' eMul.injective.injOn, hcard'⟩

/-- Rationalized-rank form of the Evertse–Schlickewei–Schmidt bound on `Fin n`: for any
characteristic-zero field `F`, any subgroup `G ≤ (Fin n → Fˣ)` with
`[Module.Finite ℚ (ℚ ⊗[ℤ] Additive G)]`, and any `a : Fin n → F`, the nondegenerate solutions
`x ∈ G` of `∑ i, a i * x i = 1` form a finite set of cardinality at most
`evertseSchlickeweiBound n (Module.finrank ℚ (ℚ ⊗[ℤ] Additive G))`. -/
theorem evertseSchlickeweiSchmidt_of_ratTensor_finrank {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (G : Subgroup (Fin n → Fˣ)) [Module.Finite ℚ (ℚ ⊗[ℤ] Additive G)] (a : Fin n → F) :
    {x : Fin n → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.Finite ∧
      ({x : Fin n → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.ncard : ℝ) ≤
        evertseSchlickeweiBound n (Module.finrank ℚ (ℚ ⊗[ℤ] Additive G)) :=
  evertseSchlickeweiSchmidt_unitEquation_bound
    (Subgroup.hasMulRankLe_of_finrank_ratTensor_le le_rfl) a

/-- Rationalized-rank form of the Evertse–Schlickewei–Schmidt bound on an arbitrary finite index
type `[Fintype ι]`. -/
theorem evertseSchlickeweiSchmidt_of_ratTensor_finrank_fintype {F ι : Type*} [Field F]
    [CharZero F] [Fintype ι] (G : Subgroup (ι → Fˣ)) [Module.Finite ℚ (ℚ ⊗[ℤ] Additive G)]
    (a : ι → F) :
    {x : ι → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.Finite ∧
      ({x : ι → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.ncard : ℝ) ≤
        evertseSchlickeweiBound (Fintype.card ι) (Module.finrank ℚ (ℚ ⊗[ℤ] Additive G)) :=
  evertseSchlickeweiSchmidt_unitEquation_bound_fintype
    (Subgroup.hasMulRankLe_of_finrank_ratTensor_le le_rfl) a

/-- Uniform projective homogeneous unit-equation bound: over any characteristic-zero field `F`, for
any subgroup `G ≤ Fˣ` with `G.HasMulRankLe r₀`, any `n : ℕ`, and any coefficients
`a : Fin (n + 1) → F`, the set of projective classes in `Projectivization F (Fin (n + 1) → F)`
represented by nondegenerate homogeneous solutions in `G^(n + 1)` is finite with cardinality at
most `evertseSchlickeweiBound n (n * r₀)`. -/
theorem ncard_projectivization_nondegenerateHomogeneousSolution_le {F : Type*} [Field F]
    [CharZero F] {G : Subgroup Fˣ} {r₀ : ℕ} (hG : G.HasMulRankLe r₀) {n : ℕ}
    (a : Fin (n + 1) → F) :
    {p : Projectivization F (Fin (n + 1) → F) |
      ∃ (x : Fin (n + 1) → F) (hx : x ≠ 0), p = Projectivization.mk F x hx ∧
        (∀ i, ∃ u ∈ G, (u : F) = x i) ∧
        IsNondegenerateHomogeneousSolution a x}.Finite ∧
      ({p : Projectivization F (Fin (n + 1) → F) |
        ∃ (x : Fin (n + 1) → F) (hx : x ≠ 0), p = Projectivization.mk F x hx ∧
          (∀ i, ∃ u ∈ G, (u : F) = x i) ∧
          IsNondegenerateHomogeneousSolution a x}.ncard : ℝ) ≤
        evertseSchlickeweiBound n (n * r₀) := by
  by_cases ha0 : a 0 = 0
  · cases n with
    | zero =>
      let P : Set (Projectivization F (Fin 1 → F)) :=
        {p | ∃ (x : Fin 1 → F) (hx : x ≠ 0), p = Projectivization.mk F x hx ∧
          (∀ i, ∃ u ∈ G, (u : F) = x i) ∧ IsNondegenerateHomogeneousSolution a x}
      have hsub : P.Subsingleton := by
        rintro p₁ ⟨x₁, hx₁, rfl, hu₁, -⟩ p₂ ⟨x₂, hx₂, rfl, hu₂, -⟩
        obtain ⟨u₁, -, h₁⟩ := hu₁ 0
        obtain ⟨u₂, -, h₂⟩ := hu₂ 0
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨u₁ * u₂⁻¹, funext fun i ↦ ?_⟩
        fin_cases i
        simp [Units.smul_def, ← h₁, ← h₂]
      exact ⟨hsub.finite,
        (Nat.cast_le.mpr ((Set.ncard_le_one hsub.finite).mpr hsub)).trans
          (by simpa using one_le_evertseSchlickeweiBound 0 (0 * r₀))⟩
    | succ m =>
      have hempty :
          {p : Projectivization F (Fin (m + 2) → F) |
            ∃ (x : Fin (m + 2) → F) (hx : x ≠ 0), p = Projectivization.mk F x hx ∧
              (∀ i, ∃ u ∈ G, (u : F) = x i) ∧
              IsNondegenerateHomogeneousSolution a x} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr ?_
        rintro p ⟨x, -, -, -, hsol⟩
        have h0 := hsol.ne_zero 0
        simp [ha0] at h0
      rw [hempty]
      exact ⟨Set.finite_empty,
        by simpa using (evertseSchlickeweiBound_pos (m + 1) ((m + 1) * r₀)).le⟩
  · let Γ : Subgroup (Fin n → Fˣ) := Subgroup.pi Set.univ fun _ : Fin n ↦ G
    have hΓ : Γ.HasMulRankLe (n * r₀) := by simpa [Γ] using hG.pi (ι := Fin n)
    have hbound :=
      evertseSchlickeweiSchmidt_unitEquation_bound hΓ (fun j : Fin n ↦ -(a j.succ) / a 0)
    have hset_eq :
        {x : Fin n → Fˣ |
          x ∈ Γ ∧ IsNondegenerateSolution (fun j : Fin n ↦ -(a j.succ) / a 0)
            (fun j ↦ (x j : F))} =
          {x : Fin n → Fˣ |
            (∀ j, x j ∈ G) ∧ IsNondegenerateSolution (fun j : Fin n ↦ -(a j.succ) / a 0)
              (fun j ↦ (x j : F))} := by
      ext x
      simp [Γ, Subgroup.mem_pi]
    rw [hset_eq] at hbound
    exact finite_and_ncard_le_of_equiv
      (projectivizationNondegenerateHomogeneousEquiv (G := G) ha0) hbound

/-- Rationalized-rank form of the projective homogeneous unit-equation bound: over any
characteristic-zero field `F` and subgroup `G ≤ Fˣ` with `[Module.Finite ℚ (ℚ ⊗[ℤ] Additive G)]`,
the projective classes of nondegenerate homogeneous solutions in `G^(n + 1)` are finite with
cardinality at most `evertseSchlickeweiBound n (n * Module.finrank ℚ (ℚ ⊗[ℤ] Additive G))`. -/
theorem ncard_projectivization_nondegenerateHomogeneousSolution_of_ratTensor {F : Type*} [Field F]
    [CharZero F] (G : Subgroup Fˣ) [Module.Finite ℚ (ℚ ⊗[ℤ] Additive G)] {n : ℕ}
    (a : Fin (n + 1) → F) :
    {p : Projectivization F (Fin (n + 1) → F) |
      ∃ (x : Fin (n + 1) → F) (hx : x ≠ 0), p = Projectivization.mk F x hx ∧
        (∀ i, ∃ u ∈ G, (u : F) = x i) ∧
        IsNondegenerateHomogeneousSolution a x}.Finite ∧
      ({p : Projectivization F (Fin (n + 1) → F) |
        ∃ (x : Fin (n + 1) → F) (hx : x ≠ 0), p = Projectivization.mk F x hx ∧
          (∀ i, ∃ u ∈ G, (u : F) = x i) ∧
          IsNondegenerateHomogeneousSolution a x}.ncard : ℝ) ≤
        evertseSchlickeweiBound n (n * Module.finrank ℚ (ℚ ⊗[ℤ] Additive G)) :=
  ncard_projectivization_nondegenerateHomogeneousSolution_le
    (Subgroup.hasMulRankLe_of_finrank_ratTensor_le le_rfl) a

end QuantitativeCorollaries

namespace NumberField

/-- **Uniform number-field `S`-unit equation bound**: for any number field `K`, any finite set
`S : Finset (HeightOneSpectrum (𝓞 K))`, any finite index type `[Fintype ι]`, and any coefficients
`a : ι → K`, the set of nondegenerate solutions `x : ι → Kˣ` in `(S.unit K)^ι` to
`∑ i, a i * x i = 1` is finite with cardinality at most
`evertseSchlickeweiBound (Fintype.card ι) (Fintype.card ι * (Units.rank K + S.card))`. -/
theorem ncard_nondegenerateSolution_sUnits_le {K ι : Type*} [Field K] [NumberField K]
    [Fintype ι] (S : Finset (HeightOneSpectrum (𝓞 K))) (a : ι → K) :
    {x : ι → Kˣ |
      (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) ∧
        IsNondegenerateSolution a (fun i ↦ (x i : K))}.Finite ∧
      ({x : ι → Kˣ |
        (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) ∧
          IsNondegenerateSolution a (fun i ↦ (x i : K))}.ncard : ℝ) ≤
        evertseSchlickeweiBound (Fintype.card ι)
          (Fintype.card ι * (NumberField.Units.rank K + S.card)) := by
  let Γ : Subgroup (ι → Kˣ) :=
    Subgroup.pi Set.univ fun _ : ι ↦ (S : Set (HeightOneSpectrum (𝓞 K))).unit K
  have hΓ : Γ.HasMulRankLe (Fintype.card ι * (NumberField.Units.rank K + S.card)) :=
    (Subgroup.HasMulRankLe.sUnits_numberField K S).pi (ι := ι)
  have hset :
      {x : ι → Kˣ | x ∈ Γ ∧ IsNondegenerateSolution a (fun i ↦ (x i : K))} =
        {x : ι → Kˣ |
          (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) ∧
            IsNondegenerateSolution a (fun i ↦ (x i : K))} := by
    ext x
    simp [Γ, Subgroup.mem_pi]
  simpa only [hset] using evertseSchlickeweiSchmidt_unitEquation_bound_fintype hΓ a

/-- Uniform number-field `S`-unit equation bound in the ring-unit carrier
`ι → ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)ˣ`, transported via
`Set.unitEquivUnitsInteger`. -/
theorem ncard_nondegenerateSolution_units_sInteger_le {K ι : Type*} [Field K] [NumberField K]
    [Fintype ι] (S : Finset (HeightOneSpectrum (𝓞 K))) (a : ι → K) :
    {x : ι → ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)ˣ |
      IsNondegenerateSolution a
        (fun i ↦ ((x i : (S : Set (HeightOneSpectrum (𝓞 K))).integer K) : K))}.Finite ∧
      ({x : ι → ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)ˣ |
        IsNondegenerateSolution a
          (fun i ↦ ((x i : (S : Set (HeightOneSpectrum (𝓞 K))).integer K) : K))}.ncard : ℝ) ≤
        evertseSchlickeweiBound (Fintype.card ι)
          (Fintype.card ι * (NumberField.Units.rank K + S.card)) :=
  finite_and_ncard_le_of_equiv
    (nondegenerateSolutionUnitsSIntegerEquiv (S : Set (HeightOneSpectrum (𝓞 K))) a)
    (ncard_nondegenerateSolution_sUnits_le S a)

/-- Uniform number-field ordinary unit equation bound in the carrier `ι → (𝓞 K)ˣ`: for any number
field `K`, `[Fintype ι]`, and `a : ι → K`, nondegenerate solutions in `(𝓞 K)ˣ` are finite with
cardinality at most `evertseSchlickeweiBound (Fintype.card ι) (Fintype.card ι * rank K)`. -/
theorem ncard_nondegenerateSolution_units_ringOfIntegers_le {K ι : Type*} [Field K]
    [NumberField K] [Fintype ι] (a : ι → K) :
    {x : ι → (𝓞 K)ˣ |
      IsNondegenerateSolution a (fun i ↦ algebraMap (𝓞 K) K (x i : 𝓞 K))}.Finite ∧
      ({x : ι → (𝓞 K)ˣ |
        IsNondegenerateSolution a (fun i ↦ algebraMap (𝓞 K) K (x i : 𝓞 K))}.ncard : ℝ) ≤
        evertseSchlickeweiBound (Fintype.card ι)
          (Fintype.card ι * NumberField.Units.rank K) := by
  have hbound := ncard_nondegenerateSolution_sUnits_le (K := K) (∅ : Finset _) a
  simp only [Finset.coe_empty, Finset.card_empty, add_zero] at hbound
  let e : {x : ι → (𝓞 K)ˣ |
        IsNondegenerateSolution a (fun i ↦ algebraMap (𝓞 K) K (x i : 𝓞 K))} ≃
      {x : ι → Kˣ |
        (∀ i, x i ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).unit K) ∧
          IsNondegenerateSolution a (fun i ↦ (x i : K))} :=
    { toFun := fun x ↦
        ⟨fun i ↦ (((Set.unitEmptyEquivUnits K).symm (x.1 i) :
            (∅ : Set (HeightOneSpectrum (𝓞 K))).unit K) : Kˣ),
          ⟨fun i ↦ ((Set.unitEmptyEquivUnits K).symm (x.1 i)).2, by
            have hval : (fun i ↦ ((((Set.unitEmptyEquivUnits K).symm (x.1 i) :
                (∅ : Set (HeightOneSpectrum (𝓞 K))).unit K) : Kˣ) : K)) =
                fun i ↦ algebraMap (𝓞 K) K (x.1 i : 𝓞 K) := by
              funext i
              simpa using (Set.algebraMap_unitEmptyEquivUnits_apply K
                ((Set.unitEmptyEquivUnits K).symm (x.1 i))).symm
            change IsNondegenerateSolution a
              (fun i ↦ ((((Set.unitEmptyEquivUnits K).symm (x.1 i) :
                (∅ : Set (HeightOneSpectrum (𝓞 K))).unit K) : Kˣ) : K))
            rw [hval]
            exact x.2⟩⟩
      invFun := fun y ↦
        ⟨fun i ↦ Set.unitEmptyEquivUnits K ⟨y.1 i, y.2.1 i⟩, by
          have hval : (fun i ↦ algebraMap (𝓞 K) K
              ((Set.unitEmptyEquivUnits K ⟨y.1 i, y.2.1 i⟩ : (𝓞 K)ˣ) : 𝓞 K)) =
              fun i ↦ (y.1 i : K) := funext fun i ↦
            Set.algebraMap_unitEmptyEquivUnits_apply K ⟨y.1 i, y.2.1 i⟩
          change IsNondegenerateSolution a
            (fun i ↦ algebraMap (𝓞 K) K
              ((Set.unitEmptyEquivUnits K ⟨y.1 i, y.2.1 i⟩ : (𝓞 K)ˣ) : 𝓞 K))
          rw [hval]
          exact y.2.2⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun y ↦ Subtype.ext (funext fun i ↦ by simp) }
  exact finite_and_ncard_le_of_equiv e hbound

/-- **Uniform projective homogeneous number-field `S`-unit bound**: for any number field `K`, finite
set `S : Finset (HeightOneSpectrum (𝓞 K))`, `n : ℕ`, and `a : Fin (n + 1) → K`, the projective
classes in `Projectivization K (Fin (n + 1) → K)` represented by nondegenerate homogeneous
solutions in `(S.unit K)^(n + 1)` form a finite set of cardinality at most
`evertseSchlickeweiBound n (n * (NumberField.Units.rank K + S.card))`. -/
theorem ncard_projectivization_nondegenerateHomogeneousSolution_sUnits_le {K : Type*} [Field K]
    [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) {n : ℕ} (a : Fin (n + 1) → K) :
    {p : Projectivization K (Fin (n + 1) → K) |
      ∃ (x : Fin (n + 1) → K) (hx : x ≠ 0), p = Projectivization.mk K x hx ∧
        (∀ i, ∃ u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K, (u : K) = x i) ∧
        IsNondegenerateHomogeneousSolution a x}.Finite ∧
      ({p : Projectivization K (Fin (n + 1) → K) |
        ∃ (x : Fin (n + 1) → K) (hx : x ≠ 0), p = Projectivization.mk K x hx ∧
          (∀ i, ∃ u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K, (u : K) = x i) ∧
          IsNondegenerateHomogeneousSolution a x}.ncard : ℝ) ≤
        evertseSchlickeweiBound n (n * (NumberField.Units.rank K + S.card)) :=
  ncard_projectivization_nondegenerateHomogeneousSolution_le
    (Subgroup.HasMulRankLe.sUnits_numberField K S) a

end NumberField

end TauCeti
