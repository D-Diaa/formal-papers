/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.CharacterMap
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.LaurentFunctions
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Quotient

/-!
# Weight Spaces of Weighted Bases, Laurent Character Bases, and Torus Annihilators

Let `R` be a commutative ring, let `κ` be a finite index set, and let `b : Basis ι R M` be an
`R`-basis of an `R`-module `M` equipped with an integral weight map `wt : ι → κ → ℤ`. Each point
`s : κ → Rˣ` of the split torus of rank `κ` acts on `M` via `TauCeti.basisWeightTorus b wt s`,
scaling `b i` by the character value `TauCeti.torusCharacter s (wt i)`. Building on
`TauCeti.LinearAlgebra.Basis.DiagonalTorus`, this module develops:

1. **Joint weight spaces and the Laurent character basis**:
   - `PaperLib.LinearAlgebra.Basis.DiagonalTorus.torusWeightSpace`: the `R`-submodule of vectors
     on which every torus point `s : κ → Rˣ` acts by `TauCeti.torusCharacter s μ`, together with
     its membership characterization, coordinate-support sufficiency criterion, and containment of
     basis vectors of weight `μ`;
   - `PaperLib.LinearAlgebra.Basis.DiagonalTorus.laurentCharBasis`: the `(κ → ℤ)`-indexed
     `K`-basis of the Laurent function subalgebra `TauCeti.laurentFunctions K κ` over an infinite
     field `K`, formed by `TauCeti.weightCharHom K μ`, together with its unit and multiplicative
     addition laws.
2. **Exact weight-space decomposition and torus-invariant subspaces over an infinite field**:
   - coordinate vanishing outside the weight fiber (`repr_eq_zero_of_mem_torusWeightSpace`), exact
     coordinate-span identification (`torusWeightSpace_eq_span_image`), fiber-cardinality
     dimension formula (`finrank_torusWeightSpace_eq_card`), lattice independence
     (`iSupIndep_torusWeightSpace`), and internal direct-sum spanning
     (`iSup_torusWeightSpace_eq_top`);
   - decomposition of torus-invariant subspaces `W ≤ V` into weight-space intersections
     (`eq_iSup_inf_torusWeightSpace_of_torus_invariant`), and basis-vector extraction when `wt` is
     injective (`self_mem_of_torus_invariant`, `eq_span_basis_of_torus_invariant`);
   - private/example sharpness checks contrasting `ZMod 2` against `ℚ`.
3. **Lattice antitonicity and contravariant functoriality of torus annihilators**:
   - behavior of `TauCeti.torusAnnihilator` on `⊥`, `⊤`, inclusions, binary joins, and arbitrary
     suprema (`torusAnnihilator_bot`, `torusAnnihilator_top`, `torusAnnihilator_antitone`,
     `torusAnnihilator_sup`, `torusAnnihilator_iSup`);
   - preimage duality along `TauCeti.torusPointMap φ` (`comap_torusPointMap_torusAnnihilator`) and
     identification of `(torusPointMap φ).ker` with `torusAnnihilator (LinearMap.range φ)`
     (`ker_torusPointMap_eq_torusAnnihilator_range`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LinearAlgebra.Basis.DiagonalTorus.torusWeightSpace`: joint weight submodule of a
  weighted basis over a commutative ring.
* `PaperLib.LinearAlgebra.Basis.DiagonalTorus.laurentCharBasis`: the character basis of
  `TauCeti.laurentFunctions K κ` over an infinite field `K`.

## Main results

* `PaperLib.LinearAlgebra.Basis.DiagonalTorus.mem_torusWeightSpace_iff`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.mem_torusWeightSpace_of_repr_eq_zero`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.basis_mem_torusWeightSpace`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.span_basis_le_torusWeightSpace`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.iSup_torusWeightSpace_eq_top`: general weight-space
  characterizations and spanning over arbitrary commutative rings.
* `PaperLib.LinearAlgebra.Basis.DiagonalTorus.coe_laurentCharBasis_apply`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.laurentCharBasis_zero`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.laurentCharBasis_add`: evaluation and multiplicative
  structure of the Laurent character basis.
* `PaperLib.LinearAlgebra.Basis.DiagonalTorus.repr_eq_zero_of_mem_torusWeightSpace`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.torusWeightSpace_eq_span_image`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.finrank_torusWeightSpace_eq_card`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.iSupIndep_torusWeightSpace`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.eq_iSup_inf_torusWeightSpace_of_torus_invariant`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.self_mem_of_torus_invariant`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.eq_span_basis_of_torus_invariant`: coordinate
  decomposition, dimension formula, and invariant-subspace splitting over infinite fields.
* `PaperLib.LinearAlgebra.Basis.DiagonalTorus.torusAnnihilator_bot`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.torusAnnihilator_top`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.torusAnnihilator_antitone`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.torusAnnihilator_sup`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.torusAnnihilator_iSup`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.comap_torusPointMap_torusAnnihilator`,
  `PaperLib.LinearAlgebra.Basis.DiagonalTorus.ker_torusPointMap_eq_torusAnnihilator_range`: lattice
  duality and contravariant pullback laws for torus annihilators.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II,
  §§1–2 & §7, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. VI, §4 & Ch.
  XIV, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

split torus, weight space, diagonalizable action, Laurent functions, torus annihilator
-/

public section

namespace PaperLib.LinearAlgebra.Basis.DiagonalTorus

open Module TauCeti

universe u v

/-! ### Joint weight spaces of a weighted basis -/

section WeightSpace

variable {ι κ R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype κ]

/-- The `μ`-weight space of an `R`-module `M` relative to an `R`-basis `b : Module.Basis ι R M`
and an integral weight map `wt : ι → κ → ℤ`, consisting of all `m : M` on which every split-torus
point `s : κ → Rˣ` acts through `TauCeti.basisWeightTorus b wt s` by the scalar
`TauCeti.torusCharacter s μ`. -/
noncomputable def torusWeightSpace (b : Module.Basis ι R M) (wt : ι → κ → ℤ) (μ : κ → ℤ) :
    Submodule R M :=
  ⨅ s : κ → Rˣ,
    Module.End.eigenspace (basisWeightTorus b wt s).toLinearMap (torusCharacter s μ : R)

/-- A vector `m` belongs to `torusWeightSpace b wt μ` if and only if every torus point
`s : κ → Rˣ` scales `m` by `TauCeti.torusCharacter s μ`. -/
@[grind =]
theorem mem_torusWeightSpace_iff {b : Module.Basis ι R M} {wt : ι → κ → ℤ} {μ : κ → ℤ} {m : M} :
    m ∈ torusWeightSpace b wt μ ↔
      ∀ s : κ → Rˣ, basisWeightTorus b wt s m = (torusCharacter s μ : R) • m := by
  simp [torusWeightSpace, Submodule.mem_iInf]

/-- Any vector whose `b`-coordinates vanish outside the fiber `{i | wt i = μ}` belongs to
`torusWeightSpace b wt μ`. -/
theorem mem_torusWeightSpace_of_repr_eq_zero {b : Module.Basis ι R M} {wt : ι → κ → ℤ}
    {μ : κ → ℤ} {m : M} (hm : ∀ i : ι, wt i ≠ μ → b.repr m i = 0) :
    m ∈ torusWeightSpace b wt μ :=
  mem_torusWeightSpace_iff.mpr fun s ↦ basisWeightTorus_apply_of_repr_eq_zero b wt s hm

/-- Every basis vector `b i` belongs to the weight space of its assigned weight `wt i`. -/
theorem basis_mem_torusWeightSpace (b : Module.Basis ι R M) (wt : ι → κ → ℤ) (i : ι) :
    b i ∈ torusWeightSpace b wt (wt i) :=
  mem_torusWeightSpace_iff.mpr fun s ↦ basisWeightTorus_basis b wt s i

/-- Over any commutative ring `R`, the `R`-span of the basis vectors of weight `μ` is contained in
`torusWeightSpace b wt μ`. -/
theorem span_basis_le_torusWeightSpace (b : Module.Basis ι R M) (wt : ι → κ → ℤ) (μ : κ → ℤ) :
    Submodule.span R (b '' {i : ι | wt i = μ}) ≤ torusWeightSpace b wt μ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, hi, rfl⟩
  rw [Set.mem_ofPred_eq] at hi
  exact hi ▸ basis_mem_torusWeightSpace b wt i

/-- Over any commutative ring `R`, the joint weight spaces `torusWeightSpace b wt μ` span `M`. -/
theorem iSup_torusWeightSpace_eq_top (b : Module.Basis ι R M) (wt : ι → κ → ℤ) :
    (⨆ μ : κ → ℤ, torusWeightSpace b wt μ) = ⊤ := by
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem (wt i) (basis_mem_torusWeightSpace b wt i)

end WeightSpace

/-! ### The Laurent character basis over an infinite field -/

section LaurentCharBasis

variable (K : Type u) [Field K] [Infinite K] (κ : Type v) [Fintype κ]

/-- Over an infinite field `K`, the `K`-valued split-torus characters `TauCeti.weightCharHom K μ`
(`μ : κ → ℤ`) form a `K`-basis of the subalgebra `TauCeti.laurentFunctions K κ` of Laurent
functions on `κ → Kˣ`. -/
noncomputable def laurentCharBasis : Module.Basis (κ → ℤ) K (laurentFunctions K κ) :=
  Module.Basis.mk
    (v := fun μ : κ → ℤ ↦ ⟨⇑(weightCharHom K μ), weightCharHom_mem_laurentFunctions K μ⟩)
    ((linearIndependent_weightCharHom K (κ := κ)).of_comp
      (laurentFunctions K κ).toSubmodule.subtype)
    (fun ⟨f, hf⟩ _ ↦ by
      have hf' : f ∈ Submodule.map (laurentFunctions K κ).toSubmodule.subtype
          (Submodule.span K (Set.range fun μ : κ → ℤ ↦
            (⟨⇑(weightCharHom K μ), weightCharHom_mem_laurentFunctions K μ⟩ :
              laurentFunctions K κ))) := by
        rw [Submodule.map_span, ← Set.range_comp]
        exact (mem_laurentFunctions_iff K κ).mp hf
      rcases Submodule.mem_map.mp hf' with ⟨⟨g, hg⟩, hmem, hEq⟩
      obtain rfl : g = f := hEq
      exact hmem)

/-- Coercing the `μ`-th Laurent character basis element to a function `(κ → Kˣ) → K` recovers
`TauCeti.weightCharHom K μ`. -/
@[simp, grind =]
theorem coe_laurentCharBasis_apply (μ : κ → ℤ) :
    ((laurentCharBasis K κ μ : laurentFunctions K κ) : (κ → Kˣ) → K) = weightCharHom K μ := by
  simp [laurentCharBasis]

/-- The zero-weight element of `laurentCharBasis K κ` is the multiplicative identity `1` of
`TauCeti.laurentFunctions K κ`. -/
@[simp]
theorem laurentCharBasis_zero : laurentCharBasis K κ 0 = 1 := by
  ext s
  simp [congrFun (coe_laurentCharBasis_apply K κ 0) s]

/-- Addition of weights in `κ → ℤ` corresponds to multiplication of basis elements in the
subalgebra `TauCeti.laurentFunctions K κ`. -/
theorem laurentCharBasis_add (μ ν : κ → ℤ) :
    laurentCharBasis K κ (μ + ν) = laurentCharBasis K κ μ * laurentCharBasis K κ ν := by
  ext s
  have h1 := congrFun (coe_laurentCharBasis_apply K κ (μ + ν)) s
  have h2 := congrFun (coe_laurentCharBasis_apply K κ μ) s
  have h3 := congrFun (coe_laurentCharBasis_apply K κ ν) s
  have hadd := congrFun (coe_weightCharHom_add K μ ν) s
  simp only [Subalgebra.coe_mul, Pi.mul_apply]
  rw [h1, h2, h3, hadd]
  rfl

end LaurentCharBasis

/-! ### Exact weight-space decomposition and torus-invariant subspaces over an infinite field -/

section InfiniteField

variable {ι κ K V : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V] [Fintype κ]

/-- Over an infinite field `K`, every vector `v ∈ torusWeightSpace b wt μ` has zero `i`-th
`b`-coordinate whenever `wt i ≠ μ`. -/
theorem repr_eq_zero_of_mem_torusWeightSpace {b : Module.Basis ι K V} {wt : ι → κ → ℤ}
    {μ : κ → ℤ} {v : V} (hv : v ∈ torusWeightSpace b wt μ) {i : ι} (hi : wt i ≠ μ) :
    b.repr v i = 0 := by
  obtain ⟨s, hs⟩ := exists_torusCharacter_ne (K := K) hi
  exact b.repr_eq_zero_of_weight_ne
    (f := fun t : κ → Kˣ ↦ (basisWeightTorus b wt t).toLinearMap)
    (a := fun j t ↦ (torusCharacter t (wt j) : K))
    (fun j t ↦ basisWeightTorus_basis b wt t j)
    (mem_torusWeightSpace_iff.mp hv)
    fun h ↦ hs (Units.ext (congrFun h s))

/-- Over an infinite field `K`, `torusWeightSpace b wt μ` is precisely the `K`-span of the basis
vectors `b i` with `wt i = μ`. -/
theorem torusWeightSpace_eq_span_image (b : Module.Basis ι K V) (wt : ι → κ → ℤ) (μ : κ → ℤ) :
    torusWeightSpace b wt μ = Submodule.span K (b '' {i : ι | wt i = μ}) := by
  refine le_antisymm (fun v hv ↦ b.mem_span_image.mpr fun i hi ↦ ?_)
    (span_basis_le_torusWeightSpace b wt μ)
  rw [Set.mem_ofPred_eq]
  by_contra hne
  exact Finsupp.mem_support_iff.mp hi (repr_eq_zero_of_mem_torusWeightSpace hv hne)

/-- Over an infinite field `K`, whenever the weight fiber `{i : ι // wt i = μ}` is finite, the
`K`-finrank of `torusWeightSpace b wt μ` equals `Nat.card {i : ι // wt i = μ}`. -/
theorem finrank_torusWeightSpace_eq_card (b : Module.Basis ι K V) (wt : ι → κ → ℤ) (μ : κ → ℤ)
    [Finite {i : ι // wt i = μ}] :
    Module.finrank K (torusWeightSpace b wt μ) = Nat.card {i : ι // wt i = μ} := by
  have := Fintype.ofFinite {i : ι // wt i = μ}
  rw [torusWeightSpace_eq_span_image b wt μ, ← Subtype.range_coe_subtype, ← Set.range_comp,
    finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective),
    Nat.card_eq_fintype_card]

private theorem repr_eq_zero_of_mem_biSup_torusWeightSpace_ne {b : Module.Basis ι K V}
    {wt : ι → κ → ℤ} {μ : κ → ℤ} {v : V}
    (hv : v ∈ ⨆ (ν : κ → ℤ) (_ : ν ≠ μ), torusWeightSpace b wt ν)
    {i : ι} (hi : wt i = μ) :
    b.repr v i = 0 := by
  induction hv using Submodule.iSup_induction' with
  | mem ν w hw =>
    induction hw using Submodule.iSup_induction' with
    | mem hν u hu => exact repr_eq_zero_of_mem_torusWeightSpace hu (hi.trans_ne hν.symm)
    | zero => simp
    | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
  | zero => simp
  | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]

/-- Over an infinite field `K`, the family of weight spaces `torusWeightSpace b wt` indexed by
`κ → ℤ` is independent in the lattice of `K`-subspaces of `V`. -/
theorem iSupIndep_torusWeightSpace (b : Module.Basis ι K V) (wt : ι → κ → ℤ) :
    iSupIndep (torusWeightSpace b wt) := by
  intro μ
  rw [Submodule.disjoint_def]
  intro v hv hsup
  refine b.repr.map_eq_zero_iff.mp (Finsupp.ext fun i ↦ ?_)
  by_cases hi : wt i = μ
  · exact repr_eq_zero_of_mem_biSup_torusWeightSpace_ne hsup hi
  · exact repr_eq_zero_of_mem_torusWeightSpace hv hi

omit [Infinite K] in
private theorem image_wt_support_subset_erase [DecidableEq (κ → ℤ)] {b : Module.Basis ι K V}
    {wt : ι → κ → ℤ} {s : κ → Kˣ} {w u : V} {μ : κ → ℤ} {c d : K}
    (hrepr : ∀ k : ι, b.repr u k = c * ((torusCharacter s (wt k) : K) - d) * b.repr w k)
    (hd : (torusCharacter s μ : K) = d) :
    (b.repr u).support.image wt ⊆ ((b.repr w).support.image wt).erase μ := by
  rintro ν hν
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hν
  have hk0 : b.repr u k ≠ 0 := Finsupp.mem_support_iff.mp hk
  rw [hrepr k] at hk0
  have hwk : b.repr w k ≠ 0 := right_ne_zero_of_mul hk0
  have hne_d : (torusCharacter s (wt k) : K) - d ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hk0)
  refine Finset.mem_erase.mpr ⟨fun hwt ↦ hne_d (by rw [hwt, hd, sub_self]),
    Finset.mem_image_of_mem wt (Finsupp.mem_support_iff.mpr hwk)⟩

omit [Infinite K] [Fintype κ] in
private theorem card_image_wt_erase_le {b : Module.Basis ι K V} {wt : ι → κ → ℤ}
    [DecidableEq (κ → ℤ)] {u w : V} {μ : κ → ℤ} {n : ℕ}
    (hsub : (b.repr u).support.image wt ⊆ ((b.repr w).support.image wt).erase μ)
    (hμ : μ ∈ (b.repr w).support.image wt)
    (hcard : ((b.repr w).support.image wt).card ≤ n + 1) :
    ((b.repr u).support.image wt).card ≤ n :=
  Nat.lt_succ_iff.mp ((Finset.card_le_card hsub).trans_lt
    ((Finset.card_erase_lt_of_mem hμ).trans_le hcard))

private theorem mem_iSup_inf_torusWeightSpace_aux [DecidableEq (κ → ℤ)]
    {b : Module.Basis ι K V} {wt : ι → κ → ℤ} {W : Submodule K V}
    (hW : ∀ s : κ → Kˣ, ∀ v ∈ W, basisWeightTorus b wt s v ∈ W) :
    ∀ (n : ℕ) (w : V), w ∈ W → ((b.repr w).support.image wt).card ≤ n →
      w ∈ ⨆ μ : κ → ℤ, W ⊓ torusWeightSpace b wt μ := by
  intro n
  induction n with
  | zero =>
    intro w _ hcard
    have hsupp : (b.repr w).support = ∅ := by
      rw [← Finset.image_eq_empty (f := wt)]
      exact Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hw0 : w = 0 := b.repr.map_eq_zero_iff.mp (Finsupp.support_eq_empty.mp hsupp)
    rw [hw0]
    exact Submodule.zero_mem _
  | succ n ih =>
    intro w hw hcard
    -- Step 1: a vector supported on at most one weight lies in a single weight intersection
    by_cases hle1 : ((b.repr w).support.image wt).card ≤ 1
    · rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨μ₀, hsub⟩
      refine Submodule.mem_iSup_of_mem μ₀ ⟨hw, mem_torusWeightSpace_of_repr_eq_zero fun i hi ↦ ?_⟩
      by_contra hne
      have himg : wt i ∈ (b.repr w).support.image wt :=
        Finset.mem_image_of_mem wt (Finsupp.mem_support_iff.mpr hne)
      exact hi (Finset.mem_singleton.mp (hsub himg))
    · -- Step 2: separate two distinct attained weights using a torus character
      push Not at hle1
      obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hne12⟩ := Finset.one_lt_card_iff.mp hle1
      obtain ⟨s, hs⟩ := exists_torusCharacter_ne (K := K) hne12
      set c₁ : K := (torusCharacter s μ₁ : K)
      set c₂ : K := (torusCharacter s μ₂ : K)
      have hc : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ hs (Units.ext h)
      set w₁ : V := (c₁ - c₂)⁻¹ • (basisWeightTorus b wt s w - c₂ • w)
      set w₂ : V := w - w₁
      have hw₁ : w₁ ∈ W := W.smul_mem _ (W.sub_mem (hW s w hw) (W.smul_mem _ hw))
      have hw₂ : w₂ ∈ W := W.sub_mem hw hw₁
      have hrepr_s (k : ι) :
          b.repr (basisWeightTorus b wt s w) k = (torusCharacter s (wt k) : K) * b.repr w k := by
        rw [basisWeightTorus_apply, repr_basisDiagonal]
      have hrepr₁ (k : ι) :
          b.repr w₁ k = (c₁ - c₂)⁻¹ * ((torusCharacter s (wt k) : K) - c₂) * b.repr w k := by
        simp only [w₁, map_smul, map_sub, Finsupp.smul_apply, Finsupp.sub_apply, hrepr_s,
          smul_eq_mul]
        ring
      have hrepr₂ (k : ι) :
          b.repr w₂ k = (-(c₁ - c₂)⁻¹) * ((torusCharacter s (wt k) : K) - c₁) * b.repr w k := by
        simp only [w₂, map_sub, Finsupp.sub_apply, hrepr₁]
        field_simp
        ring
      -- Step 3: apply the induction hypothesis to `w₁` (dropping `μ₂`) and `w₂` (dropping `μ₁`)
      have hsub₁ := image_wt_support_subset_erase (s := s) hrepr₁ rfl
      have hsub₂ := image_wt_support_subset_erase (s := s) hrepr₂ rfl
      have hcard₁ := card_image_wt_erase_le hsub₁ hμ₂ hcard
      have hcard₂ := card_image_wt_erase_le hsub₂ hμ₁ hcard
      have hsum : w₁ + w₂ = w := by simp [w₂]
      rw [← hsum]
      exact Submodule.add_mem _ (ih w₁ hw₁ hcard₁) (ih w₂ hw₂ hcard₂)

/-- Over an infinite field `K`, any subspace `W ≤ V` invariant under every torus operator
`TauCeti.basisWeightTorus b wt s` (`s : κ → Kˣ`) decomposes as the supremum of its intersections
with the weight spaces `torusWeightSpace b wt μ`. -/
theorem eq_iSup_inf_torusWeightSpace_of_torus_invariant {b : Module.Basis ι K V} {wt : ι → κ → ℤ}
    {W : Submodule K V} (hW : ∀ s : κ → Kˣ, ∀ v ∈ W, basisWeightTorus b wt s v ∈ W) :
    W = ⨆ μ : κ → ℤ, W ⊓ torusWeightSpace b wt μ := by
  classical
  exact le_antisymm
    (fun w hw ↦ mem_iSup_inf_torusWeightSpace_aux hW _ w hw le_rfl)
    (iSup_le fun _ ↦ inf_le_left)

private theorem injective_torusCharacter_val_of_injective {wt : ι → κ → ℤ}
    (hwt : Function.Injective wt) :
    Function.Injective (fun (j : ι) (s : κ → Kˣ) ↦ (torusCharacter s (wt j) : K)) := by
  intro j₁ j₂ hj
  apply hwt
  apply weightChar_injective (K := K)
  ext s
  simpa only [weightChar_apply] using congrFun hj s

/-- Over an infinite field `K`, if the weight map `wt : ι → κ → ℤ` is injective, then every
torus-invariant subspace `W ≤ V` contains each basis vector `b i` appearing with nonzero
coordinate in an element of `W`. -/
theorem self_mem_of_torus_invariant {b : Module.Basis ι K V} {wt : ι → κ → ℤ}
    (hwt : Function.Injective wt) {W : Submodule K V}
    (hW : ∀ s : κ → Kˣ, ∀ v ∈ W, basisWeightTorus b wt s v ∈ W) {w : V} (hw : w ∈ W) {i : ι}
    (hi : b.repr w i ≠ 0) :
    b i ∈ W :=
  b.self_mem_of_repr_ne_zero_of_forall
    (f := fun s : κ → Kˣ ↦ (basisWeightTorus b wt s).toLinearMap)
    (a := fun j s ↦ (torusCharacter s (wt j) : K))
    (fun j s ↦ basisWeightTorus_basis b wt s j)
    (injective_torusCharacter_val_of_injective hwt) hW hw hi

/-- Over an infinite field `K`, if the weight map `wt : ι → κ → ℤ` is injective, then every
torus-invariant subspace `W ≤ V` is spanned by the basis vectors `b i` that lie in `W`. -/
theorem eq_span_basis_of_torus_invariant {b : Module.Basis ι K V} {wt : ι → κ → ℤ}
    (hwt : Function.Injective wt) {W : Submodule K V}
    (hW : ∀ s : κ → Kˣ, ∀ v ∈ W, basisWeightTorus b wt s v ∈ W) :
    W = Submodule.span K {v | ∃ i : ι, b i = v ∧ v ∈ W} :=
  b.eq_span_self_mem_of_forall
    (f := fun s : κ → Kˣ ↦ (basisWeightTorus b wt s).toLinearMap)
    (a := fun j s ↦ (torusCharacter s (wt j) : K))
    (fun j s ↦ basisWeightTorus_basis b wt s j)
    (injective_torusCharacter_val_of_injective hwt) hW

end InfiniteField

/-! ### Sharpness examples over `ZMod 2` and `ℚ` -/

section SharpnessExamples

-- Sharpness over `ZMod 2`: trivial units collapse distinct weights into `⊤`.
example :
    let wt : Fin 2 → Fin 1 → ℤ := ![fun _ ↦ 1, fun _ ↦ 0]
    torusWeightSpace (Pi.basisFun (ZMod 2) (Fin 2)) wt (fun _ ↦ 1) = ⊤ ∧
      Submodule.span (ZMod 2)
          (Pi.basisFun (ZMod 2) (Fin 2) '' {i : Fin 2 | wt i = fun _ ↦ 1}) <
        torusWeightSpace (Pi.basisFun (ZMod 2) (Fin 2)) wt (fun _ ↦ 1) := by
  intro wt
  have hs1 : ∀ s : Fin 1 → (ZMod 2)ˣ, s = 1 := fun s ↦
    funext fun j ↦ Subsingleton.elim (s j) 1
  have htop : torusWeightSpace (Pi.basisFun (ZMod 2) (Fin 2)) wt (fun _ ↦ 1) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [mem_torusWeightSpace_iff]
    intro s
    rw [hs1 s, map_one, torusCharacter_one]
    simp
  refine ⟨htop, ?_⟩
  rw [htop, lt_top_iff_ne_top]
  intro hspan
  have hmem : Pi.basisFun (ZMod 2) (Fin 2) 1 ∈
      Submodule.span (ZMod 2)
        (Pi.basisFun (ZMod 2) (Fin 2) '' {i : Fin 2 | wt i = fun _ ↦ 1}) := by
    rw [hspan]
    exact Submodule.mem_top
  rw [(Pi.basisFun (ZMod 2) (Fin 2)).mem_span_image] at hmem
  have hsupp : (1 : Fin 2) ∈
      ((Pi.basisFun (ZMod 2) (Fin 2)).repr (Pi.basisFun (ZMod 2) (Fin 2) 1)).support := by
    simp
  have h1 : (1 : Fin 2) ∈ {i : Fin 2 | wt i = fun _ ↦ 1} := hmem hsupp
  have hne : wt 1 0 ≠ 1 := by simp [wt]
  exact hne (congrFun h1 0)

-- Non-vacuity over `ℚ`: weight `1` has dimension `1` and gives a proper nonzero weight space.
example :
    let wt : Fin 2 → Fin 1 → ℤ := ![fun _ ↦ 1, fun _ ↦ -1]
    Module.finrank ℚ (torusWeightSpace (Pi.basisFun ℚ (Fin 2)) wt (fun _ ↦ 1)) = 1 ∧
      torusWeightSpace (Pi.basisFun ℚ (Fin 2)) wt (fun _ ↦ 1) ≠ ⊥ ∧
      torusWeightSpace (Pi.basisFun ℚ (Fin 2)) wt (fun _ ↦ 1) ≠ ⊤ := by
  intro wt
  have hfr : Module.finrank ℚ (torusWeightSpace (Pi.basisFun ℚ (Fin 2)) wt (fun _ ↦ 1)) = 1 := by
    rw [finrank_torusWeightSpace_eq_card]
    have h0 : wt 0 = fun _ ↦ 1 := by
      ext j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp [wt]
    have huniq : ∀ i : Fin 2, wt i = (fun _ ↦ 1) → i = 0 := by
      intro i hi
      by_contra hne
      have hi1 : i = 1 := by omega
      have hval := congrFun hi 0
      subst hi1
      norm_num [wt] at hval
    exact Nat.card_eq_one_iff_exists.mpr
      ⟨⟨0, h0⟩, fun ⟨i, hi⟩ ↦ Subtype.ext (huniq i hi)⟩
  refine ⟨hfr, fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · rw [hbot, finrank_bot] at hfr
    exact zero_ne_one hfr
  · rw [htop, finrank_top, Module.finrank_pi] at hfr
    norm_num at hfr

end SharpnessExamples

/-! ### Lattice antitonicity and contravariant functoriality of torus annihilators -/

section TorusAnnihilator

variable {κ ι R : Type*} [Fintype κ] [CommRing R]

/-- The torus annihilator of the zero sublattice `⊥` is the entire split torus `⊤`. -/
@[scoped simp]
theorem torusAnnihilator_bot :
    torusAnnihilator (R := R) (⊥ : Submodule ℤ (κ → ℤ)) = ⊤ := by
  ext s
  simp

/-- The torus annihilator of the full character lattice `⊤` is the trivial subgroup `⊥`. -/
@[scoped simp]
theorem torusAnnihilator_top :
    torusAnnihilator (R := R) (⊤ : Submodule ℤ (κ → ℤ)) = ⊥ := by
  classical
  ext s
  simp only [mem_torusAnnihilator, Submodule.mem_top, forall_true_left, Subgroup.mem_bot]
  constructor
  · intro hs
    refine funext fun j ↦ ?_
    have hj := hs (Pi.single j 1)
    rwa [torusCharacter_single, zpow_one] at hj
  · rintro rfl μ
    exact torusCharacter_one μ

/-- Forming the torus annihilator reverses inclusions of character sublattices. -/
theorem torusAnnihilator_antitone :
    Antitone (torusAnnihilator (κ := κ) (R := R)) := by
  intro P Q hPQ s hs
  rw [mem_torusAnnihilator] at hs ⊢
  exact fun μ hμ ↦ hs μ (hPQ hμ)

private def torusCharacterKerSubmodule (s : κ → Rˣ) : Submodule ℤ (κ → ℤ) where
  carrier := {μ | torusCharacter s μ = 1}
  zero_mem' := torusCharacter_zero s
  add_mem' {μ ν} hμ hν := by
    simp only [Set.mem_ofPred_eq] at hμ hν ⊢
    rw [torusCharacter_add, hμ, hν, mul_one]
  smul_mem' z μ hμ := by
    simp only [Set.mem_ofPred_eq] at hμ ⊢
    rw [torusCharacter_zsmul, hμ, one_zpow]

private theorem mem_torusAnnihilator_iff_le_ker (Q : Submodule ℤ (κ → ℤ)) (s : κ → Rˣ) :
    s ∈ torusAnnihilator Q ↔ Q ≤ torusCharacterKerSubmodule s := by
  rw [mem_torusAnnihilator]
  rfl

/-- The torus annihilator of a binary sum of character sublattices is the intersection of their
torus annihilators. -/
@[scoped simp]
theorem torusAnnihilator_sup (P Q : Submodule ℤ (κ → ℤ)) :
    torusAnnihilator (R := R) (P ⊔ Q) = torusAnnihilator P ⊓ torusAnnihilator Q := by
  ext s
  simp only [Subgroup.mem_inf, mem_torusAnnihilator_iff_le_ker, sup_le_iff]

/-- The torus annihilator of an arbitrary supremum of character sublattices is the infimum of
their torus annihilators. -/
@[scoped simp]
theorem torusAnnihilator_iSup {α : Sort*} (P : α → Submodule ℤ (κ → ℤ)) :
    torusAnnihilator (R := R) (⨆ a, P a) = ⨅ a, torusAnnihilator (P a) := by
  ext s
  simp only [Subgroup.mem_iInf, mem_torusAnnihilator_iff_le_ker, iSup_le_iff]

/-- Pulling back a torus annihilator along the dual torus homomorphism `TauCeti.torusPointMap φ`
gives the torus annihilator of the direct image `Q.map φ`. -/
theorem comap_torusPointMap_torusAnnihilator [Fintype ι] [DecidableEq ι]
    (φ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (Q : Submodule ℤ (ι → ℤ)) :
    (torusAnnihilator (R := R) Q).comap (torusPointMap φ) = torusAnnihilator (Q.map φ) := by
  ext s
  simp only [Subgroup.mem_comap, mem_torusAnnihilator, Submodule.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, torusCharacter_torusPointMap]

/-- The kernel of `TauCeti.torusPointMap φ` equals the torus annihilator of the character image
`LinearMap.range φ`. -/
theorem ker_torusPointMap_eq_torusAnnihilator_range [Finite ι] [DecidableEq ι]
    (φ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    (torusPointMap (R := R) φ).ker = torusAnnihilator (LinearMap.range φ) := by
  ext s
  simp only [mem_ker_torusPointMap_iff, mem_torusAnnihilator, LinearMap.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff]

end TorusAnnihilator

end PaperLib.LinearAlgebra.Basis.DiagonalTorus

end
