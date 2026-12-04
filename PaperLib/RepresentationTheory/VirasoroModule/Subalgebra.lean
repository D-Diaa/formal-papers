module

public import PaperLib.RepresentationTheory.VirasoroModule.Algebra
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Lie.Quotient

/-!
# Triangular Subalgebras, Positive Tails, and Truncated Quotients of the Virasoro Algebra

This module develops the triangular decomposition and positive-mode filtration of
`VirasoroAlgebra K` over a characteristic-zero field `K`:

* `cartanSubalgebra` (`𝔙_0 = K c ⊕ K l_0`), `negSubalgebra` (`𝔙_- = ⨁_{i < 0} K l_i`),
  `nonnegSubalgebra` (`𝔙_+ = ⨁_{i ≥ 0} K l_i`), and `nonnegCentralSubalgebra` (`𝔙_+ ⊕ K c`),
  together with `isCompl_neg_nonnegCentral : IsCompl 𝔙_- (𝔙_+ ⊕ K c)` and the adapted ordered
  bases `negBasis` (indexed by `{z : ℤ // z < 0}` with `-3 < -2 < -1`) and `nonnegCentralBasis`.
* `posTailSubalgebra K n` (`𝔙_+^{(n)} = ⨁_{i > n} K l_i`), its finite generation as a Lie
  subalgebra by `{l_{n+1}, …, l_{2n+3}}` (`posTailSubalgebra_eq_lieSpan_Icc`), and its ideal
  structure `posTailIdeal K n` inside `𝔙_+`.
* `TruncatedPosVirasoro K n` (`𝔞_n = 𝔙_+ / 𝔙_+^{(n)}`), its `(n + 1)`-element basis `{l_0, …, l_n}`,
  dimension `n + 1`, abelianity at `n = 0`, and solvability for all `n : ℕ`.

## Main declarations

* `VirasoroAlgebra.cartanSubalgebra`, `VirasoroAlgebra.negSubalgebra`,
  `VirasoroAlgebra.nonnegSubalgebra`, `VirasoroAlgebra.nonnegCentralSubalgebra`,
  `VirasoroAlgebra.isCompl_neg_nonnegCentral`, `VirasoroAlgebra.negBasis`,
  `VirasoroAlgebra.nonnegCentralBasis`.
* `VirasoroAlgebra.posTailSubalgebra`, `VirasoroAlgebra.posTailSubalgebra_eq_lieSpan_Icc`,
  `VirasoroAlgebra.posTailIdeal`.
* `TruncatedPosVirasoro`, `TruncatedPosVirasoro.basis`, `TruncatedPosVirasoro.finrank_eq`,
  `TruncatedPosVirasoro.lie_gen`, `TruncatedPosVirasoro.instIsLieAbelianZero`,
  `TruncatedPosVirasoro.instIsSolvable`.
-/

public section

open LieAlgebra

namespace VirasoroAlgebra

section Subalgebras

variable (K : Type*) [Field K] [CharZero K]

private lemma mem_span_image_basis_iff (P : Option ℤ → Prop) (x : VirasoroAlgebra K) :
    x ∈ Submodule.span K (basis K '' {idx | P idx}) ↔
      ∀ idx, ¬ P idx → x.toFinsupp idx = 0 := by
  rw [Module.Basis.mem_span_image]
  constructor
  · intro h idx hP
    by_contra hne
    rw [← basis_repr_apply] at hne
    exact hP (h (Finsupp.mem_support_iff.mpr hne))
  · intro h idx hidx
    rw [Set.mem_ofPred_eq]
    by_contra hP
    have h0 : (basis K).repr x idx = 0 := by rw [basis_repr_apply]; exact h idx hP
    exact Finsupp.mem_support_iff.mp hidx h0

/-- The Cartan Lie subalgebra `𝔙_0 = K c ⊕ K l_0` of `VirasoroAlgebra K`. -/
noncomputable def cartanSubalgebra : LieSubalgebra K (VirasoroAlgebra K) where
  __ := Submodule.span K (basis K '' {idx | idx = none ∨ idx = some 0})
  lie_mem' {x y} hx hy := by
    change x ∈ Submodule.span K _ at hx
    change y ∈ Submodule.span K _ at hy
    change ⁅x, y⁆ ∈ Submodule.span K _
    rw [mem_span_image_basis_iff] at hx hy ⊢
    have hx_eq : x = x.toFinsupp none • central K + x.toFinsupp (some 0) • gen K 0 := by
      ext idx
      cases idx with
      | none => simp
      | some i =>
        by_cases hi : i = 0
        · subst hi; simp
        · have hne : some i ≠ some (0 : ℤ) := fun h ↦ hi (Option.some.inj h)
          simp [hx (some i) (by simp [hi]), Finsupp.single_eq_of_ne hne]
    have hy_eq : y = y.toFinsupp none • central K + y.toFinsupp (some 0) • gen K 0 := by
      ext idx
      cases idx with
      | none => simp
      | some i =>
        by_cases hi : i = 0
        · subst hi; simp
        · have hne : some i ≠ some (0 : ℤ) := fun h ↦ hi (Option.some.inj h)
          simp [hy (some i) (by simp [hi]), Finsupp.single_eq_of_ne hne]
    rw [hx_eq, hy_eq]
    intro idx _
    simp [lie_add, add_lie, lie_smul, smul_lie]

theorem cartanSubalgebra_def :
    (cartanSubalgebra K : Submodule K (VirasoroAlgebra K)) =
      Submodule.span K (basis K '' {idx | idx = none ∨ idx = some 0}) := by rfl

/-- `cartanSubalgebra K` is abelian. -/
instance instIsLieAbelianCartan : IsLieAbelian (cartanSubalgebra K) := by
  refine ⟨fun x y ↦ Subtype.ext ?_⟩
  change ⁅(x : VirasoroAlgebra K), (y : VirasoroAlgebra K)⁆ = 0
  have hx := (mem_span_image_basis_iff K (fun idx ↦ idx = none ∨ idx = some 0) x.1).mp x.2
  have hy := (mem_span_image_basis_iff K (fun idx ↦ idx = none ∨ idx = some 0) y.1).mp y.2
  have hx_eq : x.1 = x.1.toFinsupp none • central K + x.1.toFinsupp (some 0) • gen K 0 := by
    ext idx
    cases idx with
    | none => simp
    | some i =>
      by_cases hi : i = 0
      · subst hi; simp
      · have hne : some i ≠ some (0 : ℤ) := fun h ↦ hi (Option.some.inj h)
        simp [hx (some i) (by simp [hi]), Finsupp.single_eq_of_ne hne]
  have hy_eq : y.1 = y.1.toFinsupp none • central K + y.1.toFinsupp (some 0) • gen K 0 := by
    ext idx
    cases idx with
    | none => simp
    | some i =>
      by_cases hi : i = 0
      · subst hi; simp
      · have hne : some i ≠ some (0 : ℤ) := fun h ↦ hi (Option.some.inj h)
        simp [hy (some i) (by simp [hi]), Finsupp.single_eq_of_ne hne]
  rw [hx_eq, hy_eq]
  simp [lie_add, add_lie, lie_smul, smul_lie]

/-- The strictly negative Virasoro subalgebra `𝔙_- = ⨁_{i < 0} K l_i`. -/
noncomputable def negSubalgebra : LieSubalgebra K (VirasoroAlgebra K) where
  __ := Submodule.span K (basis K '' {idx | ∃ i < 0, idx = some i})
  lie_mem' {x y} hx hy := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        rw [basis_some, basis_some, lie_gen_gen_of_add_ne_zero (by omega), ← basis_some]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨some (i + j), ⟨i + j, by omega, rfl⟩, rfl⟩)
      · rw [lie_zero]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv; rw [lie_add]; exact Submodule.add_mem _ hu hv
      · intro r u _ hu; rw [lie_smul]; exact Submodule.smul_mem _ r hu
    · rw [zero_lie]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [add_lie]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [smul_lie]; exact Submodule.smul_mem _ r hu

theorem negSubalgebra_def :
    (negSubalgebra K : Submodule K (VirasoroAlgebra K)) =
      Submodule.span K (basis K '' {idx | ∃ i < 0, idx = some i}) := by rfl

@[simp] theorem mem_negSubalgebra_iff {x : VirasoroAlgebra K} :
    x ∈ negSubalgebra K ↔
      x.toFinsupp none = 0 ∧ ∀ i : ℤ, 0 ≤ i → x.toFinsupp (some i) = 0 := by
  change x ∈ Submodule.span K _ ↔ _
  rw [mem_span_image_basis_iff]
  constructor
  · intro h
    exact ⟨h none (by simp), fun i hi ↦ h (some i) (by simp; omega)⟩
  · rintro ⟨hn, hs⟩ idx hP
    cases idx with
    | none => exact hn
    | some i => exact hs i (by by_contra hlt; exact hP ⟨i, by omega, rfl⟩)

/-- For `i < 0`, `gen K i ∈ negSubalgebra K`. -/
theorem gen_mem_negSubalgebra {i : ℤ} (hi : i < 0) : gen K i ∈ negSubalgebra K := by
  rw [mem_negSubalgebra_iff]
  refine ⟨by simp, fun j hj ↦ ?_⟩
  have hne : some i ≠ some j := fun h ↦ by have := Option.some.inj h; omega
  simp [Finsupp.single_eq_of_ne hne.symm]

/-- The non-negative centerless Virasoro subalgebra `𝔙_+ = ⨁_{i ≥ 0} K l_i`. -/
noncomputable def nonnegSubalgebra : LieSubalgebra K (VirasoroAlgebra K) where
  __ := Submodule.span K (basis K '' {idx | ∃ i ≥ 0, idx = some i})
  lie_mem' {x y} hx hy := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        rw [basis_some, basis_some]
        by_cases hij : i + j = 0
        · have hi0 : i = 0 := by omega
          have hj0 : j = 0 := by omega
          subst hi0 hj0; simp
        · rw [lie_gen_gen_of_add_ne_zero hij, ← basis_some]
          exact Submodule.smul_mem _ _
            (Submodule.subset_span ⟨some (i + j), ⟨i + j, by omega, rfl⟩, rfl⟩)
      · rw [lie_zero]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv; rw [lie_add]; exact Submodule.add_mem _ hu hv
      · intro r u _ hu; rw [lie_smul]; exact Submodule.smul_mem _ r hu
    · rw [zero_lie]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [add_lie]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [smul_lie]; exact Submodule.smul_mem _ r hu

theorem nonnegSubalgebra_def :
    (nonnegSubalgebra K : Submodule K (VirasoroAlgebra K)) =
      Submodule.span K (basis K '' {idx | ∃ i ≥ 0, idx = some i}) := by rfl

@[simp] theorem mem_nonnegSubalgebra_iff {x : VirasoroAlgebra K} :
    x ∈ nonnegSubalgebra K ↔
      x.toFinsupp none = 0 ∧ ∀ i : ℤ, i < 0 → x.toFinsupp (some i) = 0 := by
  change x ∈ Submodule.span K _ ↔ _
  rw [mem_span_image_basis_iff]
  constructor
  · intro h
    exact ⟨h none (by simp), fun i hi ↦ h (some i) (by simp; omega)⟩
  · rintro ⟨hn, hs⟩ idx hP
    cases idx with
    | none => exact hn
    | some i => exact hs i (by by_contra hge; exact hP ⟨i, by omega, rfl⟩)

/-- For `i ≥ 0`, `gen K i ∈ nonnegSubalgebra K`. -/
theorem gen_mem_nonnegSubalgebra {i : ℤ} (hi : 0 ≤ i) : gen K i ∈ nonnegSubalgebra K := by
  rw [mem_nonnegSubalgebra_iff]
  refine ⟨by simp, fun j hj ↦ ?_⟩
  have hne : some i ≠ some j := fun h ↦ by have := Option.some.inj h; omega
  simp [Finsupp.single_eq_of_ne hne.symm]

/-- Bundled generator `l_n` (`n : ℕ`) inside `nonnegSubalgebra K`. -/
noncomputable def nonnegGen (n : ℕ) : nonnegSubalgebra K :=
  ⟨gen K n, gen_mem_nonnegSubalgebra K (Nat.cast_nonneg n)⟩

theorem nonnegGen_def (n : ℕ) :
    (nonnegGen K n : VirasoroAlgebra K) = gen K n := by rfl

@[simp] theorem coe_nonnegGen (n : ℕ) :
    (nonnegGen K n : VirasoroAlgebra K) = gen K n := by rfl

/-- The extended non-negative Virasoro subalgebra `𝔙_+ ⊕ K c`. -/
noncomputable def nonnegCentralSubalgebra : LieSubalgebra K (VirasoroAlgebra K) where
  __ := Submodule.span K (basis K '' {idx | idx = none ∨ ∃ i ≥ 0, idx = some i})
  lie_mem' {x y} hx hy := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨idx₁, h₁, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨idx₂, h₂, rfl⟩
        rcases h₁ with rfl | ⟨i, hi, rfl⟩
        · simp
        · rcases h₂ with rfl | ⟨j, hj, rfl⟩
          · simp
          · rw [basis_some, basis_some]
            by_cases hij : i + j = 0
            · have hi0 : i = 0 := by omega
              have hj0 : j = 0 := by omega
              subst hi0 hj0; simp
            · rw [lie_gen_gen_of_add_ne_zero hij, ← basis_some]
              exact Submodule.smul_mem _ _
                (Submodule.subset_span ⟨some (i + j), Or.inr ⟨i + j, by omega, rfl⟩, rfl⟩)
      · rw [lie_zero]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv; rw [lie_add]; exact Submodule.add_mem _ hu hv
      · intro r u _ hu; rw [lie_smul]; exact Submodule.smul_mem _ r hu
    · rw [zero_lie]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [add_lie]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [smul_lie]; exact Submodule.smul_mem _ r hu

theorem nonnegCentralSubalgebra_def :
    (nonnegCentralSubalgebra K : Submodule K (VirasoroAlgebra K)) =
      Submodule.span K (basis K '' {idx | idx = none ∨ ∃ i ≥ 0, idx = some i}) := by rfl

@[simp] theorem mem_nonnegCentralSubalgebra_iff {x : VirasoroAlgebra K} :
    x ∈ nonnegCentralSubalgebra K ↔ ∀ i : ℤ, i < 0 → x.toFinsupp (some i) = 0 := by
  change x ∈ Submodule.span K _ ↔ _
  rw [mem_span_image_basis_iff]
  constructor
  · intro h i hi
    exact h (some i) (by simp; omega)
  · intro h idx hP
    cases idx with
    | none => exact absurd (Or.inl rfl) hP
    | some i => exact h i (by by_contra hge; exact hP (Or.inr ⟨i, by omega, rfl⟩))

/-- `nonnegSubalgebra K` lies inside `nonnegCentralSubalgebra K`. -/
theorem nonneg_le_nonnegCentral : nonnegSubalgebra K ≤ nonnegCentralSubalgebra K :=
  fun _ hx ↦ ((mem_nonnegCentralSubalgebra_iff K).mpr ((mem_nonnegSubalgebra_iff K).mp hx).2)

/-- `central K` belongs to `nonnegCentralSubalgebra K`. -/
theorem central_mem_nonnegCentral : central K ∈ nonnegCentralSubalgebra K := by
  rw [mem_nonnegCentralSubalgebra_iff]
  intro i _
  simp [Finsupp.single_eq_of_ne (Option.some_ne_none i)]

/-- Direct-sum complementarity `𝔙 = 𝔙_- ⊕ (𝔙_+ ⊕ K c)` as `K`-vector spaces. -/
theorem isCompl_neg_nonnegCentral :
    IsCompl (negSubalgebra K : Submodule K (VirasoroAlgebra K))
      (nonnegCentralSubalgebra K : Submodule K (VirasoroAlgebra K)) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    change x ∈ negSubalgebra K ∧ x ∈ nonnegCentralSubalgebra K ↔ x = 0
    rw [mem_negSubalgebra_iff, mem_nonnegCentralSubalgebra_iff]
    constructor
    · rintro ⟨⟨hn, hge⟩, hlt⟩
      ext idx
      cases idx with
      | none => exact hn
      | some i =>
        by_cases hi : 0 ≤ i
        · exact hge i hi
        · exact hlt i (by omega)
    · rintro rfl; simp
  · classical
    ext x
    simp only [Submodule.mem_top, iff_true]
    let P : Option ℤ → Prop := fun idx ↦ match idx with | none => False | some i => i < 0
    let fneg : Option ℤ →₀ K := x.toFinsupp.filter P
    let fnonneg : Option ℤ →₀ K := x.toFinsupp.filter (fun idx ↦ ¬ P idx)
    refine Submodule.mem_sup.mpr ⟨⟨fneg⟩, ?_, ⟨fnonneg⟩, ?_, ?_⟩
    · change (⟨fneg⟩ : VirasoroAlgebra K) ∈ negSubalgebra K
      rw [mem_negSubalgebra_iff]
      refine ⟨by simp [fneg, P], fun i hi ↦ ?_⟩
      simp [fneg, P, show ¬ i < 0 by omega]
    · change (⟨fnonneg⟩ : VirasoroAlgebra K) ∈ nonnegCentralSubalgebra K
      rw [mem_nonnegCentralSubalgebra_iff]
      intro i hi
      simp [fnonneg, P, hi]
    · ext idx
      change (fneg + fnonneg) idx = x.toFinsupp idx
      rw [Finsupp.filter_add_filter_not]

/-- Ordered basis of `negSubalgebra K` indexed by `{z : ℤ // z < 0}` with the standard order
`-3 < -2 < -1` so PBW monomials multiply in principal order `⋯ l_{-2}^{i_2} l_{-1}^{i_1}`. -/
noncomputable def negBasis :
    Module.Basis {z : ℤ // z < 0} K (negSubalgebra K) :=
  let emb : {z : ℤ // z < 0} ↪ Option ℤ :=
    ⟨fun z ↦ some z.1, fun _ _ h ↦ Subtype.ext (Option.some.inj h)⟩
  Module.Basis.ofRepr
    { toFun x :=
        { support := x.1.toFinsupp.support.preimage emb emb.injective.injOn
          toFun z := x.1.toFinsupp (emb z)
          mem_support_toFun z := by simp }
      invFun f :=
        ⟨⟨f.embDomain emb⟩, by
          rw [mem_negSubalgebra_iff]
          refine ⟨?_, fun i hi ↦ ?_⟩
          · exact Finsupp.embDomain_of_notMem_range _ _ _
              (by rintro ⟨z, hz⟩; exact Option.some_ne_none _ hz)
          · exact Finsupp.embDomain_of_notMem_range _ _ _ (by
              rintro ⟨z, hz⟩
              have hzi : z.1 = i := Option.some.inj hz
              exact absurd (hzi ▸ z.2) (not_lt.mpr hi))⟩
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl
      left_inv x := by
        ext idx
        have hx := (mem_negSubalgebra_iff K).mp x.2
        cases idx with
        | none =>
          simp only [hx.1]
          exact Finsupp.embDomain_of_notMem_range _ _ _
            (by rintro ⟨z, hz⟩; exact Option.some_ne_none _ hz)
        | some i =>
          by_cases hi : i < 0
          · exact Finsupp.embDomain_apply_self emb _ ⟨i, hi⟩
          · rw [hx.2 i (by omega)]
            exact Finsupp.embDomain_of_notMem_range _ _ _ (by
              rintro ⟨z, hz⟩
              exact hi (Option.some.inj hz ▸ z.2))
      right_inv f := by ext z; exact Finsupp.embDomain_apply_self emb f z }

theorem negBasis_def (z : {z : ℤ // z < 0}) :
    (negBasis K z : VirasoroAlgebra K) = gen K z.1 := by
  let emb : {z : ℤ // z < 0} ↪ Option ℤ :=
    ⟨fun w ↦ some w.1, fun _ _ h ↦ Subtype.ext (Option.some.inj h)⟩
  ext idx
  change (Finsupp.embDomain emb (Finsupp.single z 1)) idx = (gen K z.1).toFinsupp idx
  rw [Finsupp.embDomain_single, toFinsupp_gen]; rfl

@[simp] theorem coe_negBasis (z : {z : ℤ // z < 0}) :
    (negBasis K z : VirasoroAlgebra K) = gen K z.1 := negBasis_def K z

/-- Basis of `nonnegCentralSubalgebra K` indexed by `Option ℕ` (`none` for `c` and `some n`
for `l_n`). -/
noncomputable def nonnegCentralBasis :
    Module.Basis (Option ℕ) K (nonnegCentralSubalgebra K) :=
  let emb : Option ℕ ↪ Option ℤ :=
    ⟨Option.map Nat.cast, Option.map_injective Nat.cast_injective⟩
  Module.Basis.ofRepr
    { toFun x :=
        { support := x.1.toFinsupp.support.preimage emb emb.injective.injOn
          toFun idx := x.1.toFinsupp (emb idx)
          mem_support_toFun idx := by simp }
      invFun f :=
        ⟨⟨f.embDomain emb⟩, by
          rw [mem_nonnegCentralSubalgebra_iff]
          intro i hi
          exact Finsupp.embDomain_of_notMem_range _ _ _ (by
            rintro ⟨idx, hidx⟩
            cases idx with
            | none => exact Option.some_ne_none i hidx.symm
            | some n =>
              have hni : (n : ℤ) = i := Option.some.inj hidx
              omega)⟩
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl
      left_inv x := by
        ext idx
        have hx := (mem_nonnegCentralSubalgebra_iff K).mp x.2
        cases idx with
        | none => exact Finsupp.embDomain_apply_self emb _ none
        | some i =>
          by_cases hi : 0 ≤ i
          · lift i to ℕ using hi
            exact Finsupp.embDomain_apply_self emb _ (some i)
          · rw [hx i (by omega)]
            exact Finsupp.embDomain_of_notMem_range _ _ _ (by
              rintro ⟨w, hw⟩
              cases w with
              | none => exact Option.some_ne_none i hw.symm
              | some n => have := Option.some.inj hw; omega)
      right_inv f := by ext idx; exact Finsupp.embDomain_apply_self emb f idx }

theorem nonnegCentralBasis_def (idx : Option ℕ) :
    (nonnegCentralBasis K idx : VirasoroAlgebra K) =
      match idx with | none => central K | some n => gen K n := by
  let emb : Option ℕ ↪ Option ℤ :=
    ⟨Option.map Nat.cast, Option.map_injective Nat.cast_injective⟩
  ext j
  change (Finsupp.embDomain emb (Finsupp.single idx 1)) j = _
  rw [Finsupp.embDomain_single]
  cases idx <;> simp [emb]

end Subalgebras

section PosTailAndTruncated

variable (K : Type*) [Field K] [CharZero K]

/-- The positive-tail subalgebra `𝔙_+^{(n)} = ⨁_{i > n} K l_i` (`n : ℕ`) of `VirasoroAlgebra K`.
In particular `posTailSubalgebra K 0 = 𝔙_+^{(0)} = ⨁_{i ≥ 1} K l_i`. -/
noncomputable def posTailSubalgebra (n : ℕ) : LieSubalgebra K (VirasoroAlgebra K) where
  __ := Submodule.span K (basis K '' {idx | ∃ i > (n : ℤ), idx = some i})
  lie_mem' {x y} hx hy := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        rw [basis_some, basis_some, lie_gen_gen_of_add_ne_zero (by omega), ← basis_some]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨some (i + j), ⟨i + j, by omega, rfl⟩, rfl⟩)
      · rw [lie_zero]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv; rw [lie_add]; exact Submodule.add_mem _ hu hv
      · intro r u _ hu; rw [lie_smul]; exact Submodule.smul_mem _ r hu
    · rw [zero_lie]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [add_lie]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [smul_lie]; exact Submodule.smul_mem _ r hu

theorem posTailSubalgebra_def (n : ℕ) :
    (posTailSubalgebra K n : Submodule K (VirasoroAlgebra K)) =
      Submodule.span K (basis K '' {idx | ∃ i > (n : ℤ), idx = some i}) := by rfl

@[simp] theorem mem_posTailSubalgebra_iff {n : ℕ} {x : VirasoroAlgebra K} :
    x ∈ posTailSubalgebra K n ↔
      x.toFinsupp none = 0 ∧ ∀ i : ℤ, i ≤ n → x.toFinsupp (some i) = 0 := by
  change x ∈ Submodule.span K _ ↔ _
  rw [mem_span_image_basis_iff]
  constructor
  · intro h
    exact ⟨h none (by simp), fun i hi ↦ h (some i) (by simp; omega)⟩
  · rintro ⟨hn, hs⟩ idx hP
    cases idx with
    | none => exact hn
    | some i => exact hs i (by by_contra hgt; exact hP ⟨i, by omega, rfl⟩)

/-- For `i > n`, `gen K i ∈ posTailSubalgebra K n`. -/
theorem gen_mem_posTailSubalgebra {n : ℕ} {i : ℤ} (hi : (n : ℤ) < i) :
    gen K i ∈ posTailSubalgebra K n := by
  rw [mem_posTailSubalgebra_iff]
  refine ⟨by simp, fun j hj ↦ ?_⟩
  have hne : some i ≠ some j := fun h ↦ by have := Option.some.inj h; omega
  simp [Finsupp.single_eq_of_ne hne.symm]

/-- Antitonicity `m ≤ n → 𝔙_+^{(n)} ≤ 𝔙_+^{(m)}` of the positive-tail filtration. -/
theorem posTailSubalgebra_antitone {m n : ℕ} (hmn : m ≤ n) :
    posTailSubalgebra K n ≤ posTailSubalgebra K m := by
  intro x hx
  rw [mem_posTailSubalgebra_iff] at hx ⊢
  exact ⟨hx.1, fun i hi ↦ hx.2 i (hi.trans (Nat.cast_le.mpr hmn))⟩

/-- Every positive-tail subalgebra `𝔙_+^{(n)}` lies inside `𝔙_+`. -/
theorem posTailSubalgebra_le_nonneg (n : ℕ) :
    posTailSubalgebra K n ≤ nonnegSubalgebra K := by
  intro x hx
  rw [mem_posTailSubalgebra_iff] at hx
  rw [mem_nonnegSubalgebra_iff]
  exact ⟨hx.1, fun i hi ↦ hx.2 i (by omega)⟩

/-- Finite generation of `𝔙_+^{(n)}`: as a Lie subalgebra of `VirasoroAlgebra K`,
`posTailSubalgebra K n` is generated by `{l_{n+1}, …, l_{2n+3}}`. -/
theorem posTailSubalgebra_eq_lieSpan_Icc (n : ℕ) :
    posTailSubalgebra K n =
      LieSubalgebra.lieSpan K (VirasoroAlgebra K)
        (gen K '' (Finset.Icc ((n : ℤ) + 1) (2 * (n : ℤ) + 3) : Set ℤ)) := by
  apply le_antisymm
  · change Submodule.span K _ ≤ (LieSubalgebra.lieSpan K (VirasoroAlgebra K) _).toSubmodule
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    rw [basis_some]
    change gen K i ∈ LieSubalgebra.lieSpan K (VirasoroAlgebra K) _
    have hgen : ∀ d : ℕ, gen K ((n : ℤ) + 1 + d) ∈
        LieSubalgebra.lieSpan K (VirasoroAlgebra K)
          (gen K '' (Finset.Icc ((n : ℤ) + 1) (2 * (n : ℤ) + 3) : Set ℤ)) := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        by_cases hd : d ≤ n + 2
        · apply LieSubalgebra.subset_lieSpan
          refine ⟨(n : ℤ) + 1 + d, ?_, rfl⟩
          rw [Finset.mem_coe, Finset.mem_Icc]
          omega
        · have h1 : gen K ((n : ℤ) + 1) ∈
              LieSubalgebra.lieSpan K (VirasoroAlgebra K)
                (gen K '' (Finset.Icc ((n : ℤ) + 1) (2 * (n : ℤ) + 3) : Set ℤ)) := by
            simpa using ih 0 (by omega)
          let d' : ℕ := d - (n + 1)
          have hd' : d' < d := by omega
          have h2 : gen K ((n : ℤ) + 1 + d') ∈
              LieSubalgebra.lieSpan K (VirasoroAlgebra K)
                (gen K '' (Finset.Icc ((n : ℤ) + 1) (2 * (n : ℤ) + 3) : Set ℤ)) :=
            ih d' hd'
          have hbr := (LieSubalgebra.lieSpan K (VirasoroAlgebra K) _).lie_mem h1 h2
          have hsum_idx : ((n : ℤ) + 1) + ((n : ℤ) + 1 + (d' : ℤ)) = (n : ℤ) + 1 + d := by omega
          have hsub_idx : ((n : ℤ) + 1 + (d' : ℤ) - ((n : ℤ) + 1) : ℤ) = d' := by omega
          rw [lie_gen_gen_of_add_ne_zero (by omega), hsum_idx, hsub_idx] at hbr
          have hcoef : ((d' : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
          have hsmul := (LieSubalgebra.lieSpan K (VirasoroAlgebra K)
            (gen K '' (Finset.Icc ((n : ℤ) + 1) (2 * (n : ℤ) + 3) : Set ℤ))).smul_mem
            ((d' : ℤ) : K)⁻¹ hbr
          rwa [inv_smul_smul₀ hcoef] at hsmul
    have hi_eq : i = (n : ℤ) + 1 + (i - (n + 1)).toNat := by omega
    rw [hi_eq]
    exact hgen (i - (n + 1)).toNat
  · rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Icc] at hi
    exact gen_mem_posTailSubalgebra K (by omega)

/-- `𝔙_+^{(n)}` viewed as a Lie ideal inside `nonnegSubalgebra K` (`𝔙_+`). -/
noncomputable def posTailIdeal (n : ℕ) : LieIdeal K (nonnegSubalgebra K) where
  __ := (posTailSubalgebra K n).toSubmodule.comap (nonnegSubalgebra K).incl.toLinearMap
  lie_mem {x y} hy := by
    change ⁅(x : VirasoroAlgebra K), (y : VirasoroAlgebra K)⁆ ∈ posTailSubalgebra K n
    have hy' : (y : VirasoroAlgebra K) ∈ posTailSubalgebra K n := hy
    have hx_mem : (x : VirasoroAlgebra K) ∈ nonnegSubalgebra K := x.2
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx_mem
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy'
      · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        rw [basis_some, basis_some, lie_gen_gen_of_add_ne_zero (by omega)]
        exact (posTailSubalgebra K n).smul_mem _ (gen_mem_posTailSubalgebra K (by omega))
      · rw [lie_zero]; exact (posTailSubalgebra K n).zero_mem
      · intro u v _ _ hu hv; rw [lie_add]; exact (posTailSubalgebra K n).add_mem hu hv
      · intro r u _ hu; rw [lie_smul]; exact (posTailSubalgebra K n).smul_mem r hu
    · rw [zero_lie]; exact (posTailSubalgebra K n).zero_mem
    · intro u v _ _ hu hv; rw [add_lie]; exact (posTailSubalgebra K n).add_mem hu hv
    · intro r u _ hu; rw [smul_lie]; exact (posTailSubalgebra K n).smul_mem r hu

theorem posTailIdeal_def (n : ℕ) (x : nonnegSubalgebra K) :
    x ∈ posTailIdeal K n ↔ (x : VirasoroAlgebra K) ∈ posTailSubalgebra K n := by rfl

@[simp] theorem mem_posTailIdeal_iff {n : ℕ} {x : nonnegSubalgebra K} :
    x ∈ posTailIdeal K n ↔ ∀ i : ℤ, i ≤ n → (x : VirasoroAlgebra K).toFinsupp (some i) = 0 := by
  rw [posTailIdeal_def, mem_posTailSubalgebra_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨((mem_nonnegSubalgebra_iff K).mp x.2).1, h⟩⟩

end PosTailAndTruncated

end VirasoroAlgebra

/-- The `(n + 1)`-dimensional truncated positive Virasoro quotient Lie algebra
`𝔞_n = 𝔙_+ / 𝔙_+^{(n)}`, spanned by the images of `l_0, l_1, …, l_n`. -/
abbrev TruncatedPosVirasoro (K : Type*) [Field K] [CharZero K] (n : ℕ) :=
  VirasoroAlgebra.nonnegSubalgebra K ⧸ VirasoroAlgebra.posTailIdeal K n

namespace TruncatedPosVirasoro

variable (K : Type*) [Field K] [CharZero K]

/-- Quotient Lie algebra homomorphism `𝔙_+ →ₗ⁅K⁆ TruncatedPosVirasoro K n`. -/
noncomputable def mkQ (n : ℕ) :
    VirasoroAlgebra.nonnegSubalgebra K →ₗ⁅K⁆ TruncatedPosVirasoro K n :=
  (VirasoroAlgebra.posTailIdeal K n).mkQ

theorem mkQ_def (n : ℕ) :
    mkQ K n = (VirasoroAlgebra.posTailIdeal K n).mkQ := by rfl

/-- Surjectivity of `TruncatedPosVirasoro.mkQ K n`. -/
theorem mkQ_surjective (n : ℕ) : Function.Surjective (mkQ K n) :=
  (VirasoroAlgebra.posTailIdeal K n).surjective_mkQ

/-- Image of `l_i` (`i : Fin (n + 1)`) in `TruncatedPosVirasoro K n`. -/
noncomputable def gen (n : ℕ) (i : Fin (n + 1)) : TruncatedPosVirasoro K n :=
  mkQ K n (VirasoroAlgebra.nonnegGen K i.1)

theorem gen_def (n : ℕ) (i : Fin (n + 1)) :
    gen K n i = mkQ K n (VirasoroAlgebra.nonnegGen K i.1) := by rfl

/-- Coordinate linear equivalence `TruncatedPosVirasoro K n ≃ₗ[K] (Fin (n + 1) → K)`. -/
noncomputable def coordLinearEquiv (n : ℕ) :
    TruncatedPosVirasoro K n ≃ₗ[K] (Fin (n + 1) → K) :=
  let φ : VirasoroAlgebra.nonnegSubalgebra K →ₗ[K] (Fin (n + 1) → K) :=
    { toFun x i := (x : VirasoroAlgebra K).toFinsupp (some i.1)
      map_add' u v := by ext i; simp
      map_smul' r u := by ext i; simp }
  have hφ : ∀ (u : VirasoroAlgebra.nonnegSubalgebra K) (i : Fin (n + 1)),
      φ u i = (u : VirasoroAlgebra K).toFinsupp (some i.1) := fun _ _ ↦ rfl
  have hker : (VirasoroAlgebra.posTailIdeal K n).toSubmodule ≤ LinearMap.ker φ := by
    intro x hx
    rw [LinearMap.mem_ker]
    ext i
    exact (VirasoroAlgebra.mem_posTailIdeal_iff K).mp hx i.1
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.2))
  let ψ : TruncatedPosVirasoro K n →ₗ[K] (Fin (n + 1) → K) :=
    Submodule.liftQ (VirasoroAlgebra.posTailIdeal K n).toSubmodule φ hker
  let inv : (Fin (n + 1) → K) →ₗ[K] TruncatedPosVirasoro K n :=
    { toFun f := ∑ i : Fin (n + 1), f i • gen K n i
      map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' _ _ := by simp [Finset.smul_sum, smul_smul] }
  LinearEquiv.ofLinearMap ψ inv
    (LinearMap.ext fun f ↦ by
      ext j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, inv, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hψgen : ∀ i : Fin (n + 1), ψ (gen K n i) = φ (VirasoroAlgebra.nonnegGen K i.1) := by
        intro i
        rw [gen_def, mkQ_def]
        exact Submodule.liftQ_apply _ φ (VirasoroAlgebra.nonnegGen K i.1)
      rw [Finset.sum_eq_single j]
      · rw [hψgen j, hφ]
        simp [VirasoroAlgebra.coe_nonnegGen]
      · intro i _ hij
        rw [hψgen i, hφ]
        have hij' : (i.1 : ℤ) ≠ j.1 := Nat.cast_injective.ne (Fin.val_ne_of_ne hij)
        have hopt : some (j.1 : ℤ) ≠ some (i.1 : ℤ) := fun h ↦ hij' (Option.some.inj h).symm
        rw [VirasoroAlgebra.coe_nonnegGen, VirasoroAlgebra.toFinsupp_gen,
          Finsupp.single_eq_of_ne hopt, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj)
    (LinearMap.ext fun z ↦ by
      induction z using Submodule.Quotient.induction_on with
      | H x =>
        rw [LinearMap.comp_apply, LinearMap.id_apply]
        have hψ : ψ (Submodule.Quotient.mk x) = φ x := Submodule.liftQ_apply _ φ x
        rw [hψ]
        simp only [inv, LinearMap.coe_mk, AddHom.coe_mk, gen_def, ← map_smul,
          ← map_sum, mkQ_def]
        change Submodule.Quotient.mk
            (∑ i : Fin (n + 1), φ x i • VirasoroAlgebra.nonnegGen K i.1) =
          Submodule.Quotient.mk x
        rw [Submodule.Quotient.eq, LieSubmodule.mem_toSubmodule,
          VirasoroAlgebra.mem_posTailIdeal_iff]
        intro m hm
        have hx := (VirasoroAlgebra.mem_nonnegSubalgebra_iff K).mp x.2
        by_cases hm0 : m < 0
        · have hsum0 : (∑ i : Fin (n + 1), φ x i • VirasoroAlgebra.nonnegGen K i.1 :
              VirasoroAlgebra.nonnegSubalgebra K).1.toFinsupp (some m) = 0 :=
            ((VirasoroAlgebra.mem_nonnegSubalgebra_iff K).mp
              (∑ i : Fin (n + 1), φ x i • VirasoroAlgebra.nonnegGen K i.1).2).2 m hm0
          rw [Submodule.coe_sub, VirasoroAlgebra.toFinsupp_sub, Finsupp.sub_apply,
            hsum0, hx.2 m hm0, sub_zero]
        · lift m to ℕ using (by omega)
          have hmn : m < n + 1 := by omega
          let jm : Fin (n + 1) := ⟨m, hmn⟩
          have hcoe : ((∑ i : Fin (n + 1), φ x i • VirasoroAlgebra.nonnegGen K i.1 :
              VirasoroAlgebra.nonnegSubalgebra K) : VirasoroAlgebra K) =
              ∑ i : Fin (n + 1), φ x i • VirasoroAlgebra.gen K i.1 := by
            simp
          rw [Submodule.coe_sub, VirasoroAlgebra.toFinsupp_sub, Finsupp.sub_apply, hcoe]
          have hval : (∑ i : Fin (n + 1), φ x i • VirasoroAlgebra.gen K i.1).toFinsupp (some m) =
              φ x jm := by
            have hlin :
                (∑ i : Fin (n + 1), φ x i • VirasoroAlgebra.gen K i.1).toFinsupp (some m) =
                ∑ i : Fin (n + 1), (φ x i • VirasoroAlgebra.gen K i.1).toFinsupp (some m) := by
              induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, VirasoroAlgebra.toFinsupp_add,
                  Finsupp.add_apply, ih]
            rw [hlin, Finset.sum_eq_single jm]
            · simp [jm]
            · intro i _ hij
              have hij' : (i.1 : ℤ) ≠ m := Nat.cast_injective.ne (Fin.val_ne_of_ne hij)
              have hopt : some (m : ℤ) ≠ some (i.1 : ℤ) := fun h ↦ hij' (Option.some.inj h).symm
              simp [Finsupp.single_eq_of_ne hopt]
            · intro hj; exact absurd (Finset.mem_univ jm) hj
          rw [hval]; simp [φ, jm])

theorem coordLinearEquiv_def (n : ℕ) (x : VirasoroAlgebra.nonnegSubalgebra K) (i : Fin (n + 1)) :
    coordLinearEquiv K n (mkQ K n x) i = (x : VirasoroAlgebra K).toFinsupp (some i.1) := by
  rfl

/-- Standard `(n + 1)`-element basis `{l_0, …, l_n}` of `TruncatedPosVirasoro K n`. -/
noncomputable def basis (n : ℕ) : Module.Basis (Fin (n + 1)) K (TruncatedPosVirasoro K n) :=
  Module.Basis.ofEquivFun (coordLinearEquiv K n)

theorem basis_def (n : ℕ) :
    basis K n = Module.Basis.ofEquivFun (coordLinearEquiv K n) := by rfl

@[simp] theorem basis_apply (n : ℕ) (i : Fin (n + 1)) :
    basis K n i = gen K n i := by
  rw [basis_def, Module.Basis.coe_ofEquivFun]
  simp [coordLinearEquiv, Pi.single_apply]

/-- Finite-dimensionality of `TruncatedPosVirasoro K n`. -/
instance instModuleFinite (n : ℕ) : Module.Finite K (TruncatedPosVirasoro K n) :=
  Module.Finite.of_basis (basis K n)

/-- Nontriviality of `TruncatedPosVirasoro K n`. -/
instance instNontrivial (n : ℕ) : Nontrivial (TruncatedPosVirasoro K n) :=
  ⟨⟨gen K n 0, 0, by rw [← basis_apply]; exact (basis K n).ne_zero 0⟩⟩

/-- Dimension formula `finrank K (TruncatedPosVirasoro K n) = n + 1`. -/
@[simp] theorem finrank_eq (n : ℕ) :
    Module.finrank K (TruncatedPosVirasoro K n) = n + 1 := by
  rw [Module.finrank_eq_card_basis (basis K n), Fintype.card_fin]

/-- Commutation relation in `TruncatedPosVirasoro K n`:
`⁅l_i, l_j⁆ = (j - i) • l_{i+j}` when `i + j ≤ n` and `0` when `i + j > n`. -/
@[simp] theorem lie_gen (n : ℕ) (i j : Fin (n + 1)) :
    ⁅gen K n i, gen K n j⁆ =
      if h : i.1 + j.1 ≤ n then
        ((j.1 - i.1 : ℤ) : K) • gen K n ⟨i.1 + j.1, Nat.lt_succ_of_le h⟩
      else 0 := by
  rw [gen_def, gen_def, ← LieHom.map_lie]
  have hbr : (⁅VirasoroAlgebra.nonnegGen K i.1, VirasoroAlgebra.nonnegGen K j.1⁆ :
      VirasoroAlgebra.nonnegSubalgebra K).1 =
      ((j.1 - i.1 : ℤ) : K) • VirasoroAlgebra.gen K (i.1 + j.1 : ℕ) := by
    change ⁅VirasoroAlgebra.gen K i.1, VirasoroAlgebra.gen K j.1⁆ = _
    by_cases hij0 : (i.1 : ℤ) + (j.1 : ℤ) = 0
    · have hi0 : i.1 = 0 := by omega
      have hj0 : j.1 = 0 := by omega
      simp [hi0, hj0]
    · rw [VirasoroAlgebra.lie_gen_gen_of_add_ne_zero hij0, Nat.cast_add]
  split_ifs with h
  · rw [gen_def, ← map_smul]
    congr 1
    apply Subtype.ext
    rw [hbr]; rfl
  · rw [mkQ_def, LieIdeal.mkQ_eq_zero, VirasoroAlgebra.posTailIdeal_def, hbr]
    exact (VirasoroAlgebra.posTailSubalgebra K n).smul_mem _
      (VirasoroAlgebra.gen_mem_posTailSubalgebra K (by omega))

/-- `TruncatedPosVirasoro K 0 ≃ K l_0` is an abelian Lie algebra. -/
instance instIsLieAbelianZero : IsLieAbelian (TruncatedPosVirasoro K 0) := by
  refine ⟨fun x y ↦ ?_⟩
  rw [← (basis K 0).linearCombination_repr x, ← (basis K 0).linearCombination_repr y]
  simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype]

/-- Every truncated positive Virasoro quotient `TruncatedPosVirasoro K n` is solvable:
its `k`-th derived series lies in `span {l_m : m ≥ k}` (`k ≥ 1`), vanishing at `k = n + 1`. -/
instance instIsSolvable (n : ℕ) : LieAlgebra.IsSolvable (TruncatedPosVirasoro K n) := by
  let S (k : ℕ) : Submodule K (TruncatedPosVirasoro K n) :=
    Submodule.span K {gen K n i | (i : Fin (n + 1)) (_ : k ≤ i.1 ∧ 1 ≤ i.1)}
  have hbr : ∀ k ≥ 1, ∀ x ∈ S k, ∀ y ∈ S k, ⁅x, y⁆ ∈ S (k + 1) := by
    intro k hk x hx y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, ⟨hik, hi1⟩, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, ⟨hjk, hj1⟩, rfl⟩
        rw [lie_gen]
        split_ifs with hij
        · exact Submodule.smul_mem _ _
            (Submodule.subset_span ⟨⟨i.1 + j.1, Nat.lt_succ_of_le hij⟩,
              ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩)
        · exact Submodule.zero_mem _
      · rw [lie_zero]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv; rw [lie_add]; exact Submodule.add_mem _ hu hv
      · intro r u _ hu; rw [lie_smul]; exact Submodule.smul_mem _ r hu
    · rw [zero_lie]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [add_lie]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [smul_lie]; exact Submodule.smul_mem _ r hu
  have h1 : ∀ z ∈ derivedSeries K (TruncatedPosVirasoro K n) 1, z ∈ S 1 := by
    intro z hz
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, -, y, -, rfl⟩
      rw [← (basis K n).sum_repr x, ← (basis K n).sum_repr y, sum_lie]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [lie_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [smul_lie, lie_smul, basis_apply, basis_apply, lie_gen]
      split_ifs with hij
      · by_cases hij0 : i.1 + j.1 = 0
        · have hi0 : i.1 = 0 := by omega
          have hj0 : j.1 = 0 := by omega
          simp [hi0, hj0]
        · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨⟨i.1 + j.1, Nat.lt_succ_of_le hij⟩,
              ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩)))
      · simp
    · exact Submodule.zero_mem _
    · intro u v _ _ hu hv; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; exact Submodule.smul_mem _ r hu
  have hstep : ∀ m : ℕ, ∀ z ∈ derivedSeries K (TruncatedPosVirasoro K n) (m + 1),
      z ∈ S (m + 1) := by
    intro m
    induction m with
    | zero => exact h1
    | succ m ih =>
      intro z hz
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← derivedSeries_def,
        ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨x, hx, y, hy, rfl⟩
        exact hbr (m + 1) (by omega) x (ih x hx) y (ih y hy)
      · exact Submodule.zero_mem _
      · intro u v _ _ hu hv; exact Submodule.add_mem _ hu hv
      · intro r u _ hu; exact Submodule.smul_mem _ r hu
  refine LieAlgebra.IsSolvable.mk (R := K) (k := n + 1) ?_
  rw [eq_bot_iff]
  intro z hz
  have hzS : z ∈ S (n + 1) := hstep n z hz
  have hbot : S (n + 1) = ⊥ := by
    rw [eq_bot_iff, Submodule.span_le]
    rintro _ ⟨i, ⟨hi, _⟩, rfl⟩
    omega
  rw [hbot, Submodule.mem_bot] at hzS
  rw [hzS]
  exact LieSubmodule.zero_mem _

end TruncatedPosVirasoro
