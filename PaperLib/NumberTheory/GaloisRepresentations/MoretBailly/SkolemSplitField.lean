module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.Algebra.Polynomial.XPow.SubC
public import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
public import TauCeti.FieldTheory.IntermediateField.Quadratic
public import TauCeti.NumberTheory.Multiquadratic.Degree
public import TauCeti.NumberTheory.Multiquadratic.Galois.Basic
public import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Arithmetic Moret-Bailly and Skolem Disjoint Global Splitting Extensions over `ℚ`

This module develops the unconditional arithmetic global splitting theorem of Skolem and
Moret-Bailly (Moret-Bailly 1989, Theorem 1.3 for quadratic covers of `𝔸¹ \ {0}`, and Harris,
Shepherd-Barron, and Taylor 2010, Proposition 1.3) over `ℚ` from standard Lean axioms.

Given any finite set `S` of rational primes, `p`-adic unit targets `a_p` with arbitrary precision
`p^(k_p + 1)` at `p ∈ S`, totally real signature at `∞`, and any finite-dimensional `K / ℚ` inside
a characteristic-zero field `Ω` (instantiated on `ℝ` and `AlgebraicClosure ℚ`), we construct
quadratic Galois extensions `ℚ(√D) ≤ Ω` and `2^m`-degree multiquadratic abelian Galois towers
`ℚ(√D₀, …, √D_{m-1}) ≤ Ω` linearly disjoint from `K` over `ℚ` and splitting at every `p ∈ S` with
roots congruent to `a_p` mod `p^(k_p + 1)`.

## Mathematical overview

1. **Subset-product bases and `𝔽₂`-square-class dimension bounds**: for `IsSqClassIndep d` (`2 ≠ 0`
   in `F`) and `(α i)^2 = d i` in `K`, `subsetProd α : Finset (Fin r) → K` is `F`-linearly
   independent, yielding `2 ^ r ≤ Module.finrank F K` and pigeonhole nonsquareness in `K`.
2. **Uniform odd and dyadic `p`-adic Hensel lifting (`PadicQuadSplits`)**: comparing `‖p‖ ≤ ‖2‖` in
   `ℤ_[p]` lifts `D ≡ a² (mod p^(2k + 3))` (`p ∤ a`) uniformly for `p = 2` and odd primes `p`.
3. **Prime-separated Chinese remainder discriminants (`skolemDiscrim`)**: Euclid's prime existence
   and finite-set CRT build `D_t > 0` and primes `q_t ∉ S` with `q_s ∣ D_t ↔ s = t` of valuation 1.
4. **Moret-Bailly towers, concrete witnesses (`D = 15, 65`), and sharpness counterexamples**.
-/

@[expose] public section

open Polynomial IntermediateField

namespace NumberTheory.GaloisRepresentations.SkolemSplitField

/-! ### Subset-Product Bases and `𝔽₂`-Square-Class Dimension Bounds -/

/-- A family `d : ι → F` is **`𝔽₂`-square-class independent** if no nonempty finite subset product
`∏ i ∈ s, d i` is a square in `F`. -/
def IsSqClassIndep {ι F : Type*} [Field F] (d : ι → F) : Prop :=
  ∀ s : Finset ι, s.Nonempty → ¬ IsSquare (∏ i ∈ s, d i)

/-- Subset product `∏ i ∈ s, α i`, forming the `2^r`-element monomial family on `Fin r`. -/
def subsetProd {ι M : Type*} [CommMonoid M] (α : ι → M) (s : Finset ι) : M :=
  ∏ i ∈ s, α i

/-- The empty subset product equals `1`. -/
@[simp]
theorem subsetProd_empty {ι M : Type*} [CommMonoid M] (α : ι → M) : subsetProd α ∅ = 1 :=
  Finset.prod_empty

/-- A singleton subset product evaluates to the corresponding generator. -/
@[simp]
theorem subsetProd_singleton {ι M : Type*} [CommMonoid M] (α : ι → M) (i : ι) :
    subsetProd α {i} = α i :=
  Finset.prod_singleton α i

/-- Inserting a fresh index multiplies `subsetProd` by the new generator. -/
theorem subsetProd_insert {ι M : Type*} [DecidableEq ι] [CommMonoid M] (α : ι → M)
    {i : ι} {s : Finset ι} (hi : i ∉ s) : subsetProd α (insert i s) = α i * subsetProd α s :=
  Finset.prod_insert hi

/-- Mapping the index set by an embedding reindexes `subsetProd`. -/
theorem subsetProd_map {ι' ι M : Type*} [CommMonoid M] (α : ι → M) (e : ι' ↪ ι) (s : Finset ι') :
    subsetProd α (s.map e) = subsetProd (fun j => α (e j)) s :=
  Finset.prod_map s e α

/-- Squaring `subsetProd α s` produces the subset product of squares. -/
theorem subsetProd_sq {ι M : Type*} [CommMonoid M] (α : ι → M) (s : Finset ι) :
    (subsetProd α s) ^ 2 = ∏ i ∈ s, (α i) ^ 2 := by
  rw [subsetProd, Finset.prod_pow]

/-- Over an empty index type, every family is vacuously `𝔽₂`-square-class independent. -/
@[scoped simp]
theorem isSqClassIndep_of_isEmpty {ι F : Type*} [IsEmpty ι] [Field F] (d : ι → F) :
    IsSqClassIndep d := fun _ ⟨i, _⟩ => (IsEmpty.false i).elim

/-- Pulling back `IsSqClassIndep` along an embedding preserves square-class independence. -/
theorem IsSqClassIndep.comp_emb {ι' ι F : Type*} [Field F] {d : ι → F}
    (hd : IsSqClassIndep d) (e : ι' ↪ ι) : IsSqClassIndep (fun j => d (e j)) :=
  fun s hs => Finset.prod_map s e d ▸ hd (s.map e) hs.map

/-- Every entry of an `𝔽₂`-square-class independent family is a nonsquare in `F`. -/
theorem IsSqClassIndep.not_isSquare {ι F : Type*} [Field F] {d : ι → F}
    (hd : IsSqClassIndep d) (i : ι) : ¬ IsSquare (d i) := by
  simpa using hd {i} (Finset.singleton_nonempty i)

/-- Every entry of an `𝔽₂`-square-class independent family is nonzero. -/
theorem IsSqClassIndep.ne_zero {ι F : Type*} [Field F] {d : ι → F}
    (hd : IsSqClassIndep d) (i : ι) : d i ≠ 0 :=
  fun h0 => hd.not_isSquare i (h0 ▸ IsSquare.zero)

/-- `d : Fin 1 → F` is `𝔽₂`-square-class independent iff `d 0` is not a square in `F`. -/
theorem isSqClassIndep_fin_one_iff {F : Type*} [Field F] (d : Fin 1 → F) :
    IsSqClassIndep d ↔ ¬ IsSquare (d 0) := by
  refine ⟨fun hd => hd.not_isSquare 0, fun hd0 s ⟨k, hk⟩ => ?_⟩
  have hs_eq : s = {0} := Finset.ext fun j => ⟨fun _ => Finset.mem_singleton.mpr
    (Subsingleton.elim j 0), fun hj => Finset.mem_singleton.mp hj ▸ Subsingleton.elim 0 k ▸ hk⟩
  simpa [hs_eq] using hd0

/-- Every subset product of `α` lies in `IntermediateField.adjoin F (Set.range α)`. -/
theorem subsetProd_mem_adjoin_range {ι F K : Type*} [Field F] [Field K] [Algebra F K]
    (α : ι → K) (s : Finset ι) : subsetProd α s ∈ IntermediateField.adjoin F (Set.range α) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact subsetProd_empty α ▸ one_mem _
  | insert i t hi ih =>
    exact subsetProd_insert α hi ▸ mul_mem (subset_adjoin F (Set.range α) ⟨i, rfl⟩) ih

private theorem last_notMem_map_castSucc (r : ℕ) (t : Finset (Fin r)) :
    Fin.last r ∉ t.map Fin.castSuccEmb := fun hm => by
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hm
  exact (Fin.castSucc_lt_last j).ne hj

/-- If `d : Fin (r + 1) → F` is `𝔽₂`-square-class independent (`2 ≠ 0` in `F`) and `(α i)^2 = d i`,
then `α (Fin.last r)` lies outside the subfield generated by the first `r` roots. -/
theorem last_notMem_adjoin_castSucc {F K : Type*} [Field F] [NeZero (2 : F)] [Field K]
    [Algebra F K] {r : ℕ} {d : Fin (r + 1) → F} {α : Fin (r + 1) → K}
    (hd : IsSqClassIndep d) (hα : ∀ i, (α i) ^ 2 = algebraMap F K (d i)) :
    α (Fin.last r) ∉ IntermediateField.adjoin F (Set.range fun j : Fin r => α j.castSucc) := by
  intro hmem
  obtain ⟨T, c, hdesc⟩ := TauCeti.Multiquadratic.squareClass_of_sq_mem_fintype
    (fun j : Fin r => d j.castSucc) (fun j : Fin r => α j.castSucc)
    (fun j => hα j.castSucc) (hα (Fin.last r)) hmem
  apply hd (insert (Fin.last r) (T.map Fin.castSuccEmb)) (Finset.insert_nonempty _ _)
  rw [Finset.prod_insert (last_notMem_map_castSucc r T), Finset.prod_map]
  change IsSquare (d (Fin.last r) * ∏ j ∈ T, d j.castSucc)
  exact hdesc ▸ ⟨c * ∏ j ∈ T, d j.castSucc, by ring⟩

/-- Explicit equivalence decomposing subsets of `Fin (r + 1)` along `Fin.last r`. -/
private def finsetFinSuccEquiv (r : ℕ) :
    Finset (Fin r) ⊕ Finset (Fin r) ≃ Finset (Fin (r + 1)) where
  toFun
    | Sum.inl t => t.map Fin.castSuccEmb
    | Sum.inr t => insert (Fin.last r) (t.map Fin.castSuccEmb)
  invFun s :=
    if Fin.last r ∈ s then Sum.inr (Finset.univ.filter fun j : Fin r => j.castSucc ∈ s)
    else Sum.inl (Finset.univ.filter fun j : Fin r => j.castSucc ∈ s)
  left_inv x := by
    cases x with
    | inl t =>
      simp only [last_notMem_map_castSucc r t, ↓reduceIte, Sum.inl.injEq]
      ext j
      simp [Fin.castSucc_inj]
    | inr t =>
      simp only [Finset.mem_insert_self, ↓reduceIte, Sum.inr.injEq]
      ext j
      simp [Fin.castSucc_inj]
  right_inv s := by
    by_cases hlast : Fin.last r ∈ s
    · simp only [hlast, ↓reduceIte]
      ext i
      exact Fin.lastCases (by simp [hlast]) (fun j => by simp [(Fin.castSucc_lt_last j).ne]) i
    · simp only [hlast, ↓reduceIte]
      ext i
      exact Fin.lastCases (by simp [hlast]) (fun j => by simp) i

/-- **Linear independence of `2^r` subset products for `𝔽₂`-independent square classes.** -/
theorem linearIndependent_subsetProd {F K : Type*} [Field F] [NeZero (2 : F)] [Field K]
    [Algebra F K] {r : ℕ} {d : Fin r → F} {α : Fin r → K}
    (hd : IsSqClassIndep d) (hα : ∀ i, (α i) ^ 2 = algebraMap F K (d i)) :
    LinearIndependent F (subsetProd α) := by
  induction r with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    have hdef : (default : Finset (Fin 0)) = ∅ := Finset.eq_empty_of_isEmpty _
    rw [Finset.univ_unique, hdef, Finset.sum_singleton, subsetProd_empty, Algebra.smul_def,
      mul_one] at hg
    rw [Finset.eq_empty_of_isEmpty s]
    exact (algebraMap F K).injective (by rw [hg, map_zero])
  | succ r ih =>
    set α' : Fin r → K := fun j => α j.castSucc
    have hli' : LinearIndependent F (subsetProd α') :=
      ih (hd.comp_emb Fin.castSuccEmb) (fun j => hα j.castSucc)
    set L : IntermediateField F K := IntermediateField.adjoin F (Set.range α')
    have hnotL : α (Fin.last r) ∉ L := last_notMem_adjoin_castSucc hd hα
    rw [Fintype.linearIndependent_iff]
    intro g hg
    set A : K := ∑ t : Finset (Fin r), g (t.map Fin.castSuccEmb) • subsetProd α' t
    set B : K := ∑ t : Finset (Fin r),
      g (insert (Fin.last r) (t.map Fin.castSuccEmb)) • subsetProd α' t
    have hsum_split : (∑ s : Finset (Fin (r + 1)), g s • subsetProd α s) =
        A + B * α (Fin.last r) := by
      rw [← Equiv.sum_comp (finsetFinSuccEquiv r), Fintype.sum_sum_type]
      congr 1
      · exact Finset.sum_congr rfl fun t _ => by simp [finsetFinSuccEquiv, subsetProd_map, α']
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [finsetFinSuccEquiv, Equiv.coe_fn_mk,
          subsetProd_insert α (last_notMem_map_castSucc r t), subsetProd_map]
        rw [Algebra.smul_def, Algebra.smul_def]
        change algebraMap F K _ * (α (Fin.last r) * subsetProd α' t) =
          algebraMap F K _ * subsetProd α' t * α (Fin.last r)
        ring
    have hA_mem : A ∈ L :=
      sum_mem fun t _ => L.toSubalgebra.smul_mem (subsetProd_mem_adjoin_range α' t) _
    have hB_mem : B ∈ L :=
      sum_mem fun t _ => L.toSubalgebra.smul_mem (subsetProd_mem_adjoin_range α' t) _
    have hAB : A + B * α (Fin.last r) = 0 := hsum_split ▸ hg
    have hB0 : B = 0 := by
      by_contra hBne
      have hlast_eq : α (Fin.last r) = (-A) / B := by
        rw [eq_div_iff hBne]
        linear_combination hAB
      exact hnotL (hlast_eq ▸ div_mem (neg_mem hA_mem) hB_mem)
    have hA0 : A = 0 := by simpa [hB0] using hAB
    have hg_inl := (Fintype.linearIndependent_iff.mp hli')
      (fun t => g (t.map Fin.castSuccEmb)) hA0
    have hg_inr := (Fintype.linearIndependent_iff.mp hli')
      (fun t => g (insert (Fin.last r) (t.map Fin.castSuccEmb))) hB0
    intro s
    obtain ⟨x, rfl⟩ := (finsetFinSuccEquiv r).surjective s
    exact Sum.casesOn x hg_inl hg_inr

/-- **Exponential dimension bound for `𝔽₂`-independent square classes.** -/
theorem two_pow_le_finrank_of_isSqClassIndep {F K : Type*} [Field F] [NeZero (2 : F)]
    [Field K] [Algebra F K] [FiniteDimensional F K] {r : ℕ} {d : Fin r → F}
    (hd : IsSqClassIndep d) (hsq : ∀ i : Fin r, ∃ α : K, α ^ 2 = algebraMap F K (d i)) :
    2 ^ r ≤ Module.finrank F K := by
  choose α hα using hsq
  have hcard : Fintype.card (Finset (Fin r)) = 2 ^ r := by
    rw [Fintype.card_finset, Fintype.card_fin]
  exact hcard ▸ (linearIndependent_subsetProd hd hα).fintype_card_le_finrank

/-- Variant of `two_pow_le_finrank_of_isSqClassIndep` phrased directly with `IsSquare` in `K`. -/
theorem two_pow_le_finrank_of_forall_isSquare {F K : Type*} [Field F] [NeZero (2 : F)]
    [Field K] [Algebra F K] [FiniteDimensional F K] {r : ℕ} {d : Fin r → F}
    (hd : IsSqClassIndep d) (hsq : ∀ i : Fin r, IsSquare (algebraMap F K (d i))) :
    2 ^ r ≤ Module.finrank F K :=
  two_pow_le_finrank_of_isSqClassIndep hd fun i =>
    let ⟨α, hα⟩ := hsq i
    ⟨α, by rw [sq, ← hα]⟩

/-- **Pigeonhole escape from a finite extension** when `Module.finrank F K < 2 ^ m`. -/
theorem exists_not_isSquare_of_finrank_lt_two_pow {F K : Type*} [Field F] [NeZero (2 : F)]
    [Field K] [Algebra F K] [FiniteDimensional F K] {m : ℕ} {d : Fin m → F}
    (hd : IsSqClassIndep d) (hlt : Module.finrank F K < 2 ^ m) :
    ∃ t : Fin m, ¬ IsSquare (algebraMap F K (d t)) := by
  by_contra hall
  push Not at hall
  have hle := two_pow_le_finrank_of_forall_isSquare hd hall
  omega

/-- Among any `n + 1` square-class independent elements of `F` (`n = [K : F]`), at least one
remains a nonsquare in `K`. -/
theorem exists_not_isSquare_of_isSqClassIndep_succ {F K : Type*} [Field F] [NeZero (2 : F)]
    [Field K] [Algebra F K] [FiniteDimensional F K]
    {d : Fin (Module.finrank F K + 1) → F} (hd : IsSqClassIndep d) :
    ∃ t : Fin (Module.finrank F K + 1), ¬ IsSquare (algebraMap F K (d t)) := by
  refine exists_not_isSquare_of_finrank_lt_two_pow hd ?_
  have h1 : Module.finrank F K < 2 ^ Module.finrank F K := Nat.lt_two_pow_self
  have h2 : 2 ^ Module.finrank F K ≤ 2 ^ (Module.finrank F K + 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
  omega

/-! ### Quadratic Galois Disjointness Criterion in an Ambient Extension -/

/-- A square root `β ∈ Ω` of `d ∈ F` lies in `K` iff `d` becomes a square in `K`. -/
theorem mem_intermediateField_iff_isSquare_of_sq_eq {F Ω : Type*} [Field F] [Field Ω]
    [Algebra F Ω] (K : IntermediateField F Ω) {d : F} {β : Ω}
    (hβ : β ^ 2 = algebraMap F Ω d) : β ∈ K ↔ IsSquare (algebraMap F K d) := by
  refine ⟨fun hmem => ⟨⟨β, hmem⟩, Subtype.ext (by simpa [sq] using hβ.symm)⟩, fun ⟨α, hα⟩ => ?_⟩
  have hsq : β ^ 2 = (α : Ω) ^ 2 := by
    rw [hβ, sq]
    exact congrArg Subtype.val hα
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).elim (fun h => h ▸ α.2) (fun h => h ▸ neg_mem α.2)

/-- If `β ^ 2 = algebraMap F Ω d` (`2 ≠ 0` in `F`) and `β ∉ K`, then `F⟮β⟯` is degree-`2` Galois
over `F` and linearly disjoint from `K` with `F⟮β⟯ ⊓ K = ⊥`. -/
theorem adjoin_sq_galois_and_linearDisjoint_of_notMem {F Ω : Type*} [Field F] [NeZero (2 : F)]
    [Field Ω] [Algebra F Ω] (K : IntermediateField F Ω) {d : F} {β : Ω}
    (hβ : β ^ 2 = algebraMap F Ω d) (hnotMem : β ∉ K) :
    Module.finrank F (F⟮β⟯ : IntermediateField F Ω) = 2 ∧
      IsGalois F (F⟮β⟯ : IntermediateField F Ω) ∧
      (F⟮β⟯ : IntermediateField F Ω).LinearDisjoint K ∧
      (F⟮β⟯ : IntermediateField F Ω) ⊓ K = ⊥ := by
  have hd_not_sq : ¬ IsSquare d := fun ⟨c, hc⟩ => hnotMem
    ((mem_intermediateField_iff_isSquare_of_sq_eq K hβ).mpr ⟨algebraMap F K c, by rw [hc, map_mul]⟩)
  have hfin2 : Module.finrank F (F⟮β⟯ : IntermediateField F Ω) = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hβ hd_not_sq
  have hgal : IsGalois F (F⟮β⟯ : IntermediateField F Ω) := by
    rw [← Set.range_const (ι := Unit) (c := β)]
    exact TauCeti.Multiquadratic.isGalois (d := fun _ : Unit => d) (fun _ => hβ)
  have hint : IsIntegral F β :=
    IsIntegral.of_pow (by norm_num : 0 < 2) (hβ ▸ isIntegral_algebraMap)
  set pb := IntermediateField.adjoin.powerBasis hint with hpb
  have hdim : pb.dim = 2 := by
    rw [hpb, adjoin.powerBasis_dim, ← adjoin.finrank hint, hfin2]
  have hli_K : LinearIndependent K ((F⟮β⟯ : IntermediateField F Ω).val ∘ pb.basis) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    change (∑ i : Fin pb.dim, g i • ((pb.basis i : F⟮β⟯) : Ω)) = 0 at hg
    let i0 : Fin pb.dim := ⟨0, by omega⟩
    let i1 : Fin pb.dim := ⟨1, by omega⟩
    have h0 : ((pb.basis i0 : F⟮β⟯) : Ω) = 1 := by
      rw [pb.basis_eq_pow, IntermediateField.coe_pow]
      simp [i0]
    have h1 : ((pb.basis i1 : F⟮β⟯) : Ω) = β := by
      rw [pb.basis_eq_pow, IntermediateField.coe_pow]
      simp only [i1, pow_one]
      rw [hpb, adjoin.powerBasis_gen, AdjoinSimple.coe_gen]
    have heq_univ : (Finset.univ : Finset (Fin pb.dim)) = {i0, i1} := by
      ext ⟨jv, hjv⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1,
        true_iff]
      omega
    have hne01 : i0 ≠ i1 := fun heq => by simpa [i0, i1] using congrArg Fin.val heq
    rw [heq_univ, Finset.sum_pair hne01, h0, h1, Algebra.smul_def, Algebra.smul_def] at hg
    change (g i0 : Ω) * 1 + (g i1 : Ω) * β = 0 at hg
    have hg1 : g i1 = 0 := by
      by_contra hg1_ne
      have hβ_eq : β = (-(g i0 : Ω)) / (g i1 : Ω) := by
        rw [eq_div_iff fun h0' => hg1_ne (Subtype.ext h0')]
        linear_combination hg
      exact hnotMem (hβ_eq ▸ div_mem (neg_mem (g i0).2) (g i1).2)
    have hg0 : g i0 = 0 := Subtype.ext (by simpa [hg1] using hg)
    rintro ⟨jv, hjv⟩
    rcases (by omega : jv = 0 ∨ jv = 1) with rfl | rfl
    · exact hg0
    · exact hg1
  have hdisj : (F⟮β⟯ : IntermediateField F Ω).LinearDisjoint K :=
    IntermediateField.LinearDisjoint.of_basis_left pb.basis hli_K
  exact ⟨hfin2, hgal, hdisj, hdisj.inf_eq_bot⟩

/-- Exact characterization: for `β ^ 2 = d` with `¬ IsSquare d` in `F` (`2 ≠ 0`), `F⟮β⟯` is
linearly disjoint from `K` over `F` iff `d` is not a square in `K`. -/
theorem linearDisjoint_adjoin_sq_iff {F Ω : Type*} [Field F] [NeZero (2 : F)] [Field Ω]
    [Algebra F Ω] (K : IntermediateField F Ω) {d : F} {β : Ω}
    (hβ : β ^ 2 = algebraMap F Ω d) (hd : ¬ IsSquare d) :
    (F⟮β⟯ : IntermediateField F Ω).LinearDisjoint K ↔ ¬ IsSquare (algebraMap F K d) := by
  rw [← mem_intermediateField_iff_isSquare_of_sq_eq K hβ]
  refine ⟨fun hdisj hmem => ?_, fun hnotMem =>
    (adjoin_sq_galois_and_linearDisjoint_of_notMem K hβ hnotMem).2.2.1⟩
  have hbot : (F⟮β⟯ : IntermediateField F Ω) = ⊥ :=
    inf_eq_left.mpr (adjoin_simple_le_iff.mpr hmem) ▸ hdisj.inf_eq_bot
  have hfin2 := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hβ hd
  rw [hbot, IntermediateField.finrank_bot] at hfin2
  omega

/-! ### Uniform Odd and Dyadic `p`-adic Hensel Splitting -/

/-- `PadicQuadSplits p D a k` asserts that `X ^ 2 - D` has an integral `p`-adic root `y ∈ ℤ_[p]`
congruent to `a` modulo `p ^ (k + 1)`. -/
def PadicQuadSplits (p : ℕ) [Fact p.Prime] (D : ℕ) (a : ℤ) (k : ℕ) : Prop :=
  ∃ y : ℤ_[p], y ^ 2 = (D : ℤ_[p]) ∧ (p : ℤ_[p]) ^ (k + 1) ∣ (y - (a : ℤ_[p]))

/-- For `D = a.natAbs ^ 2`, `PadicQuadSplits p (a.natAbs ^ 2) a k` holds via `y = a`. -/
@[simp]
theorem padicQuadSplits_natAbs_sq (p : ℕ) [Fact p.Prime] (a : ℤ) (k : ℕ) :
    PadicQuadSplits p (a.natAbs ^ 2) a k := by
  refine ⟨(a : ℤ_[p]), ?_, by simp⟩
  have hsq : ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
  rw [← Int.cast_natCast, hsq, Int.cast_pow]

/-- Monotonicity of `PadicQuadSplits` when lowering congruence precision `k₁ ≤ k₂`. -/
theorem PadicQuadSplits.mono_precision {p : ℕ} [Fact p.Prime] {D : ℕ} {a : ℤ}
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (h : PadicQuadSplits p D a k₂) : PadicQuadSplits p D a k₁ :=
  let ⟨y, hy2, hdvd⟩ := h
  ⟨y, hy2, dvd_trans (pow_dvd_pow _ (Nat.add_le_add_right hle 1)) hdvd⟩

/-- `PadicQuadSplits p D a k` yields `PadicInt.toZModPow (k + 1) y = (a : ZMod (p ^ (k + 1)))`. -/
theorem PadicQuadSplits.exists_toZModPow_eq {p : ℕ} [Fact p.Prime] {D : ℕ} {a : ℤ} {k : ℕ}
    (h : PadicQuadSplits p D a k) :
    ∃ y : ℤ_[p], y ^ 2 = (D : ℤ_[p]) ∧
      PadicInt.toZModPow (k + 1) y = (a : ZMod (p ^ (k + 1))) := by
  obtain ⟨y, hy2, ⟨w, hw⟩⟩ := h
  have hp0 : ((p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 1))) = 0 := CharP.cast_eq_zero _ _
  have hsub : PadicInt.toZModPow (k + 1) (y - (a : ℤ_[p])) = 0 := by
    rw [hw, map_mul, map_pow, map_natCast, ← Nat.cast_pow, hp0, zero_mul]
  exact ⟨y, hy2, sub_eq_zero.mp (by rwa [map_sub, map_intCast] at hsub)⟩

/-- `PadicQuadSplits p D a k` implies that `X ^ 2 - C (D : ℚ_[p])` splits over `ℚ_[p]`. -/
theorem PadicQuadSplits.splits_padic {p : ℕ} [Fact p.Prime] {D : ℕ} {a : ℤ} {k : ℕ}
    (h : PadicQuadSplits p D a k) : ((X : ℚ_[p][X]) ^ 2 - C (D : ℚ_[p])).Splits := by
  obtain ⟨y, hy2, _⟩ := h
  have hyQ : (y : ℚ_[p]) ^ 2 = (D : ℚ_[p]) := by
    rw [← PadicInt.coe_pow, hy2, PadicInt.coe_natCast]
  have hfac : ((X : ℚ_[p][X]) ^ 2 - C (D : ℚ_[p])) =
      (X - C (y : ℚ_[p])) * (X - C (-(y : ℚ_[p]))) := by
    rw [← hyQ, C_pow, map_neg]
    ring
  exact hfac ▸ (Splits.X_sub_C (y : ℚ_[p])).mul (Splits.X_sub_C (-(y : ℚ_[p])))

private theorem norm_sq_sub_le_of_modEq {p : ℕ} [Fact p.Prime] {D e : ℕ} {a : ℤ}
    (hmod : D ≡ a.natAbs ^ 2 [MOD p ^ e]) :
    ‖(a : ℤ_[p]) ^ 2 - (D : ℤ_[p])‖ ≤ ‖(p : ℤ_[p])‖ ^ e := by
  have hmod_z : (D : ℤ) ≡ ((a.natAbs ^ 2 : ℕ) : ℤ) [ZMOD ((p ^ e : ℕ) : ℤ)] :=
    Int.natCast_modEq_iff.mpr hmod
  have hsq : ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
  rw [hsq, Nat.cast_pow] at hmod_z
  obtain ⟨w, hw⟩ := hmod_z.dvd
  have hpadic : (a : ℤ_[p]) ^ 2 - (D : ℤ_[p]) = (p : ℤ_[p]) ^ e * (w : ℤ_[p]) := by
    exact_mod_cast hw
  rw [hpadic, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (PadicInt.norm_le_one _)

/-- Shared Hensel-lifting core for `X ^ 2 - D` over `ℤ_[p]` from norm bounds on `a ^ 2 - D`. -/
private theorem padicQuadSplits_of_norm_sq_sub {p : ℕ} [Fact p.Prime] {D : ℕ} {a : ℤ} {k : ℕ}
    (ha : ¬ (p : ℤ) ∣ a)
    (hhensel_le : ‖(a : ℤ_[p]) ^ 2 - (D : ℤ_[p])‖ < ‖(2 : ℤ_[p])‖ ^ 2)
    (hjet_le : ‖(a : ℤ_[p]) ^ 2 - (D : ℤ_[p])‖ ≤ ‖(p : ℤ_[p])‖ ^ (k + 1) * ‖(2 : ℤ_[p])‖) :
    PadicQuadSplits p D a k := by
  have hnorm_a : ‖(a : ℤ_[p])‖ = 1 :=
    PadicInt.isUnit_iff.mp (PadicInt.isUnit_intCast_iff.mpr ha)
  have hnorm_2_pos : 0 < ‖(2 : ℤ_[p])‖ := norm_pos_iff.mpr (by norm_num)
  set F : Polynomial ℤ_[p] := X ^ 2 - C (D : ℤ_[p])
  have haeval : F.aeval (a : ℤ_[p]) = (a : ℤ_[p]) ^ 2 - (D : ℤ_[p]) := by simp [F]
  have hdF : F.derivative = C 2 * X := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C]
    simp
  have hnorm_deriv : ‖F.derivative.aeval (a : ℤ_[p])‖ = ‖(2 : ℤ_[p])‖ := by
    rw [hdF]
    simp [norm_mul, hnorm_a]
  obtain ⟨y, hy_root, hy_dist, _, _⟩ :=
    hensels_lemma (by rwa [haeval, hnorm_deriv] :
      ‖F.aeval (a : ℤ_[p])‖ < ‖F.derivative.aeval (a : ℤ_[p])‖ ^ 2)
  have hy2 : y ^ 2 = (D : ℤ_[p]) := by simpa [F, sub_eq_zero] using hy_root
  rw [hnorm_deriv] at hy_dist
  have hnorm_sum : ‖y + (a : ℤ_[p])‖ = ‖(2 : ℤ_[p])‖ := by
    have hdecomp : y + (a : ℤ_[p]) = (y - (a : ℤ_[p])) + 2 * (a : ℤ_[p]) := by ring
    have h2a : ‖2 * (a : ℤ_[p])‖ = ‖(2 : ℤ_[p])‖ := by rw [norm_mul, hnorm_a, mul_one]
    rw [hdecomp, PadicInt.norm_add_eq_max_of_ne (h2a ▸ hy_dist.ne), h2a,
      max_eq_right (le_of_lt hy_dist)]
  have hprod_norm : ‖y - (a : ℤ_[p])‖ * ‖(2 : ℤ_[p])‖ ≤
      ‖(p : ℤ_[p])‖ ^ (k + 1) * ‖(2 : ℤ_[p])‖ := by
    calc ‖y - (a : ℤ_[p])‖ * ‖(2 : ℤ_[p])‖
        = ‖(y - (a : ℤ_[p])) * (y + (a : ℤ_[p]))‖ := by rw [← hnorm_sum, norm_mul]
      _ = ‖y ^ 2 - (a : ℤ_[p]) ^ 2‖ := congrArg norm (by ring)
      _ = ‖(a : ℤ_[p]) ^ 2 - (D : ℤ_[p])‖ := by rw [hy2, norm_sub_rev]
      _ ≤ ‖(p : ℤ_[p])‖ ^ (k + 1) * ‖(2 : ℤ_[p])‖ := hjet_le
  have hnorm_sub : ‖y - (a : ℤ_[p])‖ ≤ ‖((p : ℤ_[p]) ^ (k + 1))‖ := by
    rw [norm_pow]
    exact le_of_mul_le_mul_right hprod_norm hnorm_2_pos
  exact ⟨y, hy2, PadicInt.dvd_of_norm_le hnorm_sub⟩

/-- **Uniform odd and dyadic `p`-adic Hensel lifting for `X ^ 2 - D` modulo `p ^ (2 * k + 3)`.** -/
theorem padicQuadSplits_of_modEq (p : ℕ) [Fact p.Prime] {D : ℕ} {a : ℤ} {k : ℕ}
    (ha : ¬ (p : ℤ) ∣ a) (hmod : D ≡ a.natAbs ^ 2 [MOD p ^ (2 * k + 3)]) :
    PadicQuadSplits p D a k := by
  have hple2 : ‖(p : ℤ_[p])‖ ≤ ‖(2 : ℤ_[p])‖ := by
    by_cases hp2 : p = 2
    · subst hp2
      exact le_rfl
    · rw [PadicInt.isUnit_iff.mp (PadicInt.isUnit_two hp2)]
      exact PadicInt.norm_le_one _
  have hnorm_le := norm_sq_sub_le_of_modEq hmod
  have hnorm_2_pos : 0 < ‖(2 : ℤ_[p])‖ := norm_pos_iff.mpr (by norm_num)
  refine padicQuadSplits_of_norm_sq_sub ha ?_ ?_
  · have hp_pow1 : ‖(p : ℤ_[p])‖ ^ (2 * k) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one _)
    have hplt1 : ‖(p : ℤ_[p])‖ < 1 := PadicInt.norm_p_lt_one
    calc ‖(a : ℤ_[p]) ^ 2 - (D : ℤ_[p])‖
        ≤ (‖(p : ℤ_[p])‖ ^ (2 * k) * ‖(p : ℤ_[p])‖) * ‖(p : ℤ_[p])‖ ^ 2 :=
            hnorm_le.trans_eq (by ring)
      _ ≤ (1 * ‖(p : ℤ_[p])‖) * ‖(2 : ℤ_[p])‖ ^ 2 := by gcongr
      _ < 1 * ‖(2 : ℤ_[p])‖ ^ 2 :=
          mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hnorm_2_pos)
      _ = ‖(2 : ℤ_[p])‖ ^ 2 := one_mul _
  · have hp_pow1 : ‖(p : ℤ_[p])‖ ^ (k + 1) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one _)
    calc ‖(a : ℤ_[p]) ^ 2 - (D : ℤ_[p])‖
        ≤ ‖(p : ℤ_[p])‖ ^ (k + 1) * ‖(p : ℤ_[p])‖ ^ (k + 1) * ‖(p : ℤ_[p])‖ :=
            hnorm_le.trans_eq (by ring)
      _ ≤ ‖(p : ℤ_[p])‖ ^ (k + 1) * 1 * ‖(2 : ℤ_[p])‖ := by gcongr
      _ = ‖(p : ℤ_[p])‖ ^ (k + 1) * ‖(2 : ℤ_[p])‖ := by ring

/-- **Odd-prime Hensel lifting at optimal modulus `p ^ (2 * k + 1)`.** -/
theorem padicQuadSplits_of_odd_modEq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {D : ℕ} {a : ℤ} {k : ℕ} (ha : ¬ (p : ℤ) ∣ a)
    (hmod : D ≡ a.natAbs ^ 2 [MOD p ^ (2 * k + 1)]) :
    PadicQuadSplits p D a k := by
  have hnorm_2 : ‖(2 : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp (PadicInt.isUnit_two hp2)
  have hnorm_le := norm_sq_sub_le_of_modEq hmod
  refine padicQuadSplits_of_norm_sq_sub ha ?_ ?_
  · rw [hnorm_2, one_pow]
    exact hnorm_le.trans_lt (pow_lt_one₀ (norm_nonneg _) PadicInt.norm_p_lt_one (by omega))
  · rw [hnorm_2, mul_one]
    have hp_pow1 : ‖(p : ℤ_[p])‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one _)
    calc ‖(a : ℤ_[p]) ^ 2 - (D : ℤ_[p])‖
        ≤ ‖(p : ℤ_[p])‖ ^ k * ‖(p : ℤ_[p])‖ ^ (k + 1) := hnorm_le.trans_eq (by ring)
      _ ≤ 1 * ‖(p : ℤ_[p])‖ ^ (k + 1) := by gcongr
      _ = ‖(p : ℤ_[p])‖ ^ (k + 1) := one_mul _

/-! ### Prime-Separated Chinese Remainder Discriminants over `ℚ` -/

/-- Finite-set Chinese remainder existence theorem returning a strictly positive solution `D > 0`
to pairwise coprime positive moduli. -/
theorem exists_pos_nat_modEq_finset {α : Type*} (T : Finset α) (m r : α → ℕ)
    (hpos : ∀ i ∈ T, 0 < m i)
    (hcop : (T : Set α).Pairwise fun i j => (m i).Coprime (m j)) :
    ∃ D : ℕ, 0 < D ∧ ∀ i ∈ T, D ≡ r i [MOD m i] := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, Nat.one_pos, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | insert u s hu ih =>
    have hpos_s : ∀ i ∈ s, 0 < m i := fun i hi => hpos i (Finset.mem_insert_of_mem hi)
    obtain ⟨x₀, _, hx₀⟩ := ih hpos_s (hcop.mono (Finset.subset_insert u s))
    set M : ℕ := ∏ i ∈ s, m i
    have hcop_M : (m u).Coprime M := Nat.coprime_prod_right_iff.mpr fun i hi =>
      hcop (Finset.mem_insert_self u s) (Finset.mem_insert_of_mem hi)
        (fun h => hu (h ▸ hi))
    let crt := Nat.chineseRemainder hcop_M (r u) x₀
    refine ⟨crt.val + m u * M,
      Nat.add_pos_right _ (Nat.mul_pos (hpos u (Finset.mem_insert_self u s))
        (Finset.prod_pos hpos_s)), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · have hmul : m i * M ≡ 0 [MOD m i] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      simpa using crt.prop.1.add hmul
    · have hdvd : m i ∣ M := Finset.dvd_prod_of_mem m his
      have hmul : m u * M ≡ 0 [MOD m i] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_trans hdvd (dvd_mul_left M (m u)))
      have hadd := (crt.prop.2.of_dvd hdvd).add hmul
      rw [add_zero] at hadd
      exact hadd.trans (hx₀ i his)

/-- If a rational prime `q` divides `N` to exact power `1` (`q ∣ N` and `¬ q ^ 2 ∣ N`), then
`padicValNat q N = 1` and `(N : ℚ)` is not a square in `ℚ`. -/
theorem padicValNat_eq_one_and_not_isSquare_rat {q N : ℕ} (hq : q.Prime)
    (hdvd : q ∣ N) (hnot_sq : ¬ q ^ 2 ∣ N) :
    padicValNat q N = 1 ∧ ¬ IsSquare (N : ℚ) := by
  have hN0 : N ≠ 0 := fun h0 => hnot_sq (h0 ▸ dvd_zero _)
  have hmult : multiplicity q N = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by rwa [pow_one]) hnot_sq
  refine ⟨Nat.padicValNat_def.trans hmult, ?_⟩
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact hN0 (Nat.cast_eq_zero.mp hr)
  have _ : Fact q.Prime := ⟨hq⟩
  have hval_lhs : padicValRat q (N : ℚ) = 1 := by rw [padicValRat.of_nat, hmult, Nat.cast_one]
  have hval_rhs : padicValRat q (r * r) = 2 * padicValRat q r := by
    rw [padicValRat.mul hr0 hr0]
    ring
  rw [hr, hval_rhs] at hval_lhs
  omega

/-- If a prime `q` divides `D s` to exact power `1` (`s ∈ I`) and divides no other `D t` for
`t ∈ I` (`t ≠ s`), then `q` divides `∏ t ∈ I, D t` to exact power `1` and the rational product is
not a square in `ℚ`. -/
theorem prod_padicValNat_eq_one_and_not_isSquare_rat {ι : Type*}
    {I : Finset ι} {s : ι} (hs : s ∈ I) {q : ℕ} (hq : q.Prime) {D : ι → ℕ}
    (hdvd_s : q ∣ D s) (hnot_sq_s : ¬ q ^ 2 ∣ D s)
    (hnot_other : ∀ t ∈ I, t ≠ s → ¬ q ∣ D t) :
    padicValNat q (∏ t ∈ I, D t) = 1 ∧ ¬ IsSquare (∏ t ∈ I, (D t : ℚ)) := by
  classical
  set P : ℕ := ∏ t ∈ I.erase s, D t
  have hprod_eq : (∏ t ∈ I, D t) = D s * P := (Finset.mul_prod_erase I D hs).symm
  have hnot_dvd_finset : ∀ S' : Finset ι, (∀ t ∈ S', ¬ q ∣ D t) → ¬ q ∣ ∏ t ∈ S', D t := by
    intro S'
    induction S' using Finset.induction_on with
    | empty => exact fun _ => hq.not_dvd_one
    | insert a u ha ih =>
      intro hno hd
      rw [Finset.prod_insert ha] at hd
      rcases hq.dvd_mul.mp hd with hqa | hqu
      · exact hno a (Finset.mem_insert_self a u) hqa
      · exact ih (fun t ht => hno t (Finset.mem_insert_of_mem ht)) hqu
  have hnot_dvd_P : ¬ q ∣ P := hnot_dvd_finset (I.erase s) fun t ht_er =>
    hnot_other t (Finset.mem_of_mem_erase ht_er) (Finset.ne_of_mem_erase ht_er)
  have hq_dvd_prod : q ∣ ∏ t ∈ I, D t := hprod_eq ▸ dvd_mul_of_dvd_left hdvd_s P
  have hq2_not_dvd_prod : ¬ q ^ 2 ∣ ∏ t ∈ I, D t := by
    rw [hprod_eq]
    intro hq2
    obtain ⟨m, hm⟩ := hdvd_s
    have hmul_dvd : q * q ∣ q * (m * P) := by
      have heq : D s * P = q * (m * P) := by rw [hm, mul_assoc]
      rwa [← sq, ← heq]
    rcases hq.dvd_mul.mp ((Nat.mul_dvd_mul_iff_left hq.pos).mp hmul_dvd) with hqm | hqP
    · exact hnot_sq_s (hm ▸ sq q ▸ Nat.mul_dvd_mul_left q hqm)
    · exact hnot_dvd_P hqP
  have hboth := padicValNat_eq_one_and_not_isSquare_rat hq hq_dvd_prod hq2_not_dvd_prod
  refine ⟨hboth.1, ?_⟩
  rw [← Nat.cast_prod]
  exact hboth.2

/-- Triangular prime-separation criterion: if primes `p : Fin r → ℕ` satisfy `p i ∣ f i`,
`¬ p i ^ 2 ∣ f i`, and `∀ j < i, ¬ p i ∣ f j`, then `fun i => (f i : ℚ)` is `𝔽₂`-square-class
independent over `ℚ`. -/
theorem isSqClassIndep_rat_of_triangular_primes {r : ℕ} {f p : Fin r → ℕ}
    (hp : ∀ i, (p i).Prime) (hdvd : ∀ i, p i ∣ f i) (hnot_sq : ∀ i, ¬ (p i) ^ 2 ∣ f i)
    (htri : ∀ i j, j < i → ¬ p i ∣ f j) :
    IsSqClassIndep (fun i : Fin r => (f i : ℚ)) := by
  intro s hs
  let m := s.max' hs
  exact (prod_padicValNat_eq_one_and_not_isSquare_rat (Finset.max'_mem s hs) (hp m)
    (hdvd m) (hnot_sq m) fun t ht htm =>
      htri m t (lt_of_le_of_ne (Finset.le_max' s t ht) htm)).2

/-- Next auxiliary prime strictly exceeding `B + 1`, chosen constructively via Euclid's theorem. -/
noncomputable def nextSkolemPrime (B : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (B + 2))

private theorem nextSkolemPrime_spec (B : ℕ) :
    B + 2 ≤ nextSkolemPrime B ∧ (nextSkolemPrime B).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (B + 2))

/-- Prime index pool `(insert q (S ∪ Q)).filter Nat.Prime` for one Chinese remainder step. -/
def skolemPrimePool (S Q : Finset ℕ) (q : ℕ) : Finset ℕ :=
  (insert q (S ∪ Q)).filter Nat.Prime

/-- Prime-power modulus assigned to each prime `ℓ` in a Chinese remainder step. -/
def skolemModulus (S : Finset ℕ) (k : ℕ → ℕ) (q ℓ : ℕ) : ℕ :=
  ℓ ^ (if ℓ = q then 2 else if ℓ ∈ S then 2 * k ℓ + 3 else 1)

/-- Target residue assigned to each prime `ℓ` in a Chinese remainder step. -/
def skolemResidue (S : Finset ℕ) (a : ℕ → ℤ) (q ℓ : ℕ) : ℕ :=
  if ℓ = q then q else if ℓ ∈ S then (a ℓ).natAbs ^ 2 else 1

/-- Existence of a strictly positive solution to the step Chinese remainder system. -/
theorem exists_skolemDiscrim_modEq (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ)
    (Q : Finset ℕ) (q : ℕ) :
    ∃ D : ℕ, 0 < D ∧
      ∀ ℓ ∈ skolemPrimePool S Q q,
        D ≡ skolemResidue S a q ℓ [MOD skolemModulus S k q ℓ] := by
  refine exists_pos_nat_modEq_finset (skolemPrimePool S Q q)
    (skolemModulus S k q) (skolemResidue S a q)
    (fun _ hx => pow_pos (Finset.mem_filter.mp hx).2.pos _) ?_
  intro _ h₁ _ h₂ hne
  exact ((Nat.coprime_primes (Finset.mem_filter.mp h₁).2
    (Finset.mem_filter.mp h₂).2).mpr hne).pow _ _

/-- Canonical positive Chinese remainder discriminant associated to `S`, `a`, `k`, `Q`, and `q`. -/
noncomputable def nextSkolemDiscrim (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ)
    (Q : Finset ℕ) (q : ℕ) : ℕ :=
  Nat.find (exists_skolemDiscrim_modEq S a k Q q)

private theorem nextSkolemDiscrim_spec (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ)
    (Q : Finset ℕ) (q : ℕ) :
    0 < nextSkolemDiscrim S a k Q q ∧
      ∀ ℓ ∈ skolemPrimePool S Q q,
        nextSkolemDiscrim S a k Q q ≡ skolemResidue S a q ℓ [MOD skolemModulus S k q ℓ] :=
  Nat.find_spec (exists_skolemDiscrim_modEq S a k Q q)

/-- Iterated state `(Q_t, B_t)` accumulating the first `t` auxiliary primes `Q_t` and a common
upper bound `B_t` on `S`, `Q_t`, and all previous discriminants. -/
noncomputable def skolemState (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) : ℕ → Finset ℕ × ℕ
  | 0 => (∅, S.sup id)
  | t + 1 =>
    let st := skolemState S a k t
    let q := nextSkolemPrime st.2
    let D := nextSkolemDiscrim S a k st.1 q
    (insert q st.1, max st.2 (max q D))

/-- Base state of `skolemState` at `t = 0`. -/
@[simp]
theorem skolemState_zero (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) :
    skolemState S a k 0 = (∅, S.sup id) :=
  rfl

/-- Successor transition of `skolemState`. -/
@[simp]
theorem skolemState_succ (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) (t : ℕ) :
    skolemState S a k (t + 1) =
      let st := skolemState S a k t
      let q := nextSkolemPrime st.2
      let D := nextSkolemDiscrim S a k st.1 q
      (insert q st.1, max st.2 (max q D)) :=
  rfl

/-- The `t`-th auxiliary separating prime `q_t` outside `S`. -/
noncomputable def skolemPrime (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) (t : ℕ) : ℕ :=
  nextSkolemPrime (skolemState S a k t).2

/-- The `t`-th positive Chinese remainder discriminant `D_t`. -/
noncomputable def skolemDiscrim (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) (t : ℕ) : ℕ :=
  nextSkolemDiscrim S a k (skolemState S a k t).1 (skolemPrime S a k t)

private theorem skolemState_snd_mono (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) :
    Monotone fun t => (skolemState S a k t).2 :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

private theorem sup_S_le_skolemState_snd (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) (t : ℕ) :
    S.sup id ≤ (skolemState S a k t).2 :=
  skolemState_snd_mono S a k (Nat.zero_le t)

private theorem skolemPrime_le_succ_snd (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) (t : ℕ) :
    skolemPrime S a k t ≤ (skolemState S a k (t + 1)).2 :=
  le_trans (le_max_left _ _) (le_max_right _ _)

private theorem skolemDiscrim_le_succ_snd (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) (t : ℕ) :
    skolemDiscrim S a k t ≤ (skolemState S a k (t + 1)).2 :=
  le_trans (le_max_right _ _) (le_max_right _ _)

private theorem skolemPrime_mem_state_fst (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ)
    {j t : ℕ} (hjt : j < t) :
    skolemPrime S a k j ∈ (skolemState S a k t).1 := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjt with hlt | rfl
    · exact Finset.mem_insert_of_mem (ih hlt)
    · exact Finset.mem_insert_self _ _

/-- Every `skolemPrime S a k t` is a rational prime. -/
theorem skolemPrime_prime (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) (t : ℕ) :
    (skolemPrime S a k t).Prime :=
  (nextSkolemPrime_spec (skolemState S a k t).2).2

/-- Every `skolemPrime S a k t` lies strictly outside the prescribed set `S`. -/
theorem skolemPrime_notMem (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) (t : ℕ) :
    skolemPrime S a k t ∉ S := by
  intro hm
  have h1 : skolemPrime S a k t ≤ S.sup id := Finset.le_sup (f := id) hm
  have h2 : S.sup id ≤ (skolemState S a k t).2 := sup_S_le_skolemState_snd S a k t
  have h3 : (skolemState S a k t).2 + 2 ≤ skolemPrime S a k t :=
    (nextSkolemPrime_spec (skolemState S a k t).2).1
  omega

/-- The auxiliary primes `skolemPrime S a k` are strictly increasing (`q_0 < q_1 < ⋯`). -/
theorem skolemPrime_strictMono (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) :
    StrictMono (skolemPrime S a k) := by
  intro j t hjt
  have h1 : skolemPrime S a k j ≤ (skolemState S a k (j + 1)).2 := skolemPrime_le_succ_snd S a k j
  have h2 : (skolemState S a k (j + 1)).2 ≤ (skolemState S a k t).2 :=
    skolemState_snd_mono S a k (Nat.succ_le_of_lt hjt)
  have h3 : (skolemState S a k t).2 + 2 ≤ skolemPrime S a k t :=
    (nextSkolemPrime_spec (skolemState S a k t).2).1
  omega

/-- Every discriminant `skolemDiscrim S a k t` is strictly positive (`0 < D_t`). -/
theorem skolemDiscrim_pos (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) (t : ℕ) :
    0 < skolemDiscrim S a k t :=
  (nextSkolemDiscrim_spec S a k (skolemState S a k t).1 (skolemPrime S a k t)).1

/-- At every prime `p ∈ S`, `skolemDiscrim S a k t` satisfies the local congruence
`D_t ≡ (a p).natAbs ^ 2 [MOD p ^ (2 * k p + 3)]`. -/
theorem skolemDiscrim_modEq (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) (t : ℕ)
    {p : ℕ} (hpS : p ∈ S) (hp : p.Prime) :
    skolemDiscrim S a k t ≡ (a p).natAbs ^ 2 [MOD p ^ (2 * k p + 3)] := by
  have hp_mem : p ∈ skolemPrimePool S (skolemState S a k t).1 (skolemPrime S a k t) :=
    Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hpS), hp⟩
  have hne : p ≠ skolemPrime S a k t := fun h => skolemPrime_notMem S a k t (h ▸ hpS)
  have hspec := (nextSkolemDiscrim_spec S a k (skolemState S a k t).1
    (skolemPrime S a k t)).2 p hp_mem
  simpa [skolemDiscrim, skolemResidue, skolemModulus, hne, hpS] using hspec

/-- Each `skolemDiscrim S a k t` has exact `q_t`-adic valuation `1` (`q_t ∣ D_t` and
`¬ q_t ^ 2 ∣ D_t`). -/
theorem skolemDiscrim_dvd_and_not_sq_dvd (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) (t : ℕ) :
    skolemPrime S a k t ∣ skolemDiscrim S a k t ∧
      ¬ (skolemPrime S a k t) ^ 2 ∣ skolemDiscrim S a k t := by
  set q := skolemPrime S a k t
  have hq : q.Prime := skolemPrime_prime S a k t
  have hq_mem : q ∈ skolemPrimePool S (skolemState S a k t).1 q :=
    Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hq⟩
  have hspec := (nextSkolemDiscrim_spec S a k (skolemState S a k t).1 q).2 q hq_mem
  have hmod_q2 : skolemDiscrim S a k t ≡ q [MOD q ^ 2] := by
    simpa [skolemDiscrim, skolemResidue, skolemModulus, q] using hspec
  have hmod_q : skolemDiscrim S a k t ≡ q [MOD q] :=
    hmod_q2.of_dvd (dvd_pow_self q (by norm_num : 2 ≠ 0))
  have hdvd : q ∣ skolemDiscrim S a k t :=
    Nat.modEq_zero_iff_dvd.mp (hmod_q.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  refine ⟨hdvd, fun hq2_dvd => ?_⟩
  have hq2_q : q ^ 2 ∣ q :=
    Nat.modEq_zero_iff_dvd.mp (hmod_q2.symm.trans (Nat.modEq_zero_iff_dvd.mpr hq2_dvd))
  have hle : q ^ 2 ≤ q := Nat.le_of_dvd hq.pos hq2_q
  have h2 : 2 ≤ q := hq.two_le
  nlinarith

/-- Exact valuation `padicValNat (skolemPrime S a k t) (skolemDiscrim S a k t) = 1`. -/
theorem skolemDiscrim_padicValNat_self (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) (t : ℕ) :
    padicValNat (skolemPrime S a k t) (skolemDiscrim S a k t) = 1 :=
  let ⟨hdvd, hnot_sq⟩ := skolemDiscrim_dvd_and_not_sq_dvd S a k t
  (padicValNat_eq_one_and_not_isSquare_rat (skolemPrime_prime S a k t) hdvd hnot_sq).1

/-- Kronecker-delta prime separation: for `s ≠ t`, `skolemPrime S a k s` does not divide
`skolemDiscrim S a k t`. -/
theorem skolemPrime_not_dvd_of_ne (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ)
    {s t : ℕ} (hne : s ≠ t) :
    ¬ skolemPrime S a k s ∣ skolemDiscrim S a k t := by
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · set qs := skolemPrime S a k s
    have hqs : qs.Prime := skolemPrime_prime S a k s
    have hqs_not_S : qs ∉ S := skolemPrime_notMem S a k s
    have hqs_ne_qt : qs ≠ skolemPrime S a k t := (skolemPrime_strictMono S a k hlt).ne
    have hqs_mem : qs ∈ skolemPrimePool S (skolemState S a k t).1 (skolemPrime S a k t) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _
          (skolemPrime_mem_state_fst S a k hlt)), hqs⟩
    have hspec := (nextSkolemDiscrim_spec S a k (skolemState S a k t).1
      (skolemPrime S a k t)).2 qs hqs_mem
    have hmod1 : skolemDiscrim S a k t ≡ 1 [MOD qs] := by
      simpa [skolemDiscrim, skolemResidue, skolemModulus, qs, hqs_ne_qt, hqs_not_S] using hspec
    exact fun hdvd => hqs.not_dvd_one
      (Nat.modEq_zero_iff_dvd.mp (hmod1.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd)))
  · exact False.elim (hne rfl)
  · have h1 : skolemDiscrim S a k t ≤ (skolemState S a k (t + 1)).2 :=
      skolemDiscrim_le_succ_snd S a k t
    have h2 : (skolemState S a k (t + 1)).2 ≤ (skolemState S a k s).2 :=
      skolemState_snd_mono S a k (Nat.succ_le_of_lt hgt)
    have h3 : (skolemState S a k s).2 + 2 ≤ skolemPrime S a k s :=
      (nextSkolemPrime_spec (skolemState S a k s).2).1
    exact Nat.not_dvd_of_pos_of_lt (skolemDiscrim_pos S a k t) (by omega)

/-- In particular, for every `j < t`, `¬ skolemPrime S a k j ∣ skolemDiscrim S a k t`. -/
theorem skolemPrime_not_dvd_of_lt (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ)
    {j t : ℕ} (hjt : j < t) :
    ¬ skolemPrime S a k j ∣ skolemDiscrim S a k t :=
  skolemPrime_not_dvd_of_ne S a k hjt.ne

/-- For every nonempty finite subset `I : Finset ℕ`, the product `∏ t ∈ I, D_t` has exact
`q_{max I}`-adic valuation `1` and is not a square in `ℚ`. -/
theorem skolemDiscrim_prod_padicValNat_max_and_not_isSquare (S : Finset ℕ) (a : ℕ → ℤ)
    (k : ℕ → ℕ) {I : Finset ℕ} (hI : I.Nonempty) :
    padicValNat (skolemPrime S a k (I.max' hI)) (∏ t ∈ I, skolemDiscrim S a k t) = 1 ∧
      ¬ IsSquare (∏ t ∈ I, (skolemDiscrim S a k t : ℚ)) := by
  obtain ⟨hdvd_s, hnot_sq_s⟩ := skolemDiscrim_dvd_and_not_sq_dvd S a k (I.max' hI)
  exact prod_padicValNat_eq_one_and_not_isSquare_rat (Finset.max'_mem I hI)
    (skolemPrime_prime S a k _) hdvd_s hnot_sq_s
    (fun _ _ hts => skolemPrime_not_dvd_of_ne S a k hts.symm)

/-- **Unconditional `𝔽₂`-square-class independence of `skolemDiscrim` prefixes.**
For every length `m : ℕ`, the family `i : Fin m ↦ (skolemDiscrim S a k i : ℚ)` is
`𝔽₂`-square-class independent over `ℚ`. -/
theorem isSqClassIndep_skolemDiscrim (S : Finset ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) (m : ℕ) :
    IsSqClassIndep (fun i : Fin m => (skolemDiscrim S a k i : ℚ)) := by
  intro s hs
  have hprod : (∏ i ∈ s, (skolemDiscrim S a k i : ℚ)) =
      ∏ t ∈ s.map Fin.valEmbedding, (skolemDiscrim S a k t : ℚ) :=
    (Finset.prod_map s Fin.valEmbedding (fun t => (skolemDiscrim S a k t : ℚ))).symm
  rw [hprod]
  exact (skolemDiscrim_prod_padicValNat_max_and_not_isSquare S a k hs.map).2

/-! ### Unconditional Moret-Bailly and Skolem Splitting Theorems over `ℚ` -/

/-- **Unconditional Quadratic Moret-Bailly / Skolem Disjoint Global Splitting Theorem over `ℚ`.**
Let `Ω` be a characteristic-zero field in which every positive integer admits a square root
(`∀ D : ℕ, 0 < D → ∃ β : Ω, β ^ 2 = (D : Ω)`), let `S : Finset ℕ` be any finite set of primes,
`a : ℕ → ℤ` local `p`-adic unit targets (`∀ p ∈ S, ¬ (p : ℤ) ∣ a p`), `k : ℕ → ℕ` precision
exponents, and `K : IntermediateField ℚ Ω` any finite-dimensional extension of `ℚ`.
Then there exist `D > 0` and `β ∈ Ω` with `β ^ 2 = D` such that `ℚ⟮β⟯` is a degree-`2` Galois
extension of `ℚ` linearly disjoint from `K` over `ℚ`, while `X ^ 2 - D` splits completely in
`ℚ_[p]` with a root in `ℤ_[p]` congruent to `a p` modulo `p ^ (k p + 1)` for every `p ∈ S`. -/
theorem exists_disjoint_quad_skolem_split {Ω : Type*} [Field Ω] [CharZero Ω]
    (hΩ : ∀ D : ℕ, 0 < D → ∃ β : Ω, β ^ 2 = (D : Ω))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a : ℕ → ℤ) (ha : ∀ p ∈ S, ¬ (p : ℤ) ∣ a p) (k : ℕ → ℕ)
    (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] :
    ∃ (D : ℕ) (β : Ω), 0 < D ∧ β ^ 2 = (D : Ω) ∧ ¬ IsSquare (D : ℚ) ∧
      Module.finrank ℚ (ℚ⟮β⟯ : IntermediateField ℚ Ω) = 2 ∧
      IsGalois ℚ (ℚ⟮β⟯ : IntermediateField ℚ Ω) ∧
      (ℚ⟮β⟯ : IntermediateField ℚ Ω).LinearDisjoint K ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∈ S →
        PadicQuadSplits p D (a p) (k p) ∧ ((X : ℚ_[p][X]) ^ 2 - C (D : ℚ_[p])).Splits) := by
  have hindep := isSqClassIndep_skolemDiscrim S a k (Module.finrank ℚ K + 1)
  obtain ⟨t, hnot_sq_K⟩ := exists_not_isSquare_of_isSqClassIndep_succ (K := K) hindep
  set D : ℕ := skolemDiscrim S a k t
  obtain ⟨β, hβ⟩ := hΩ D (skolemDiscrim_pos S a k t)
  have hβ_alg : β ^ 2 = algebraMap ℚ Ω (D : ℚ) := by simpa using hβ
  have hnotMem : β ∉ K := fun hm =>
    hnot_sq_K ((mem_intermediateField_iff_isSquare_of_sq_eq K hβ_alg).mp hm)
  obtain ⟨hfin2, hgal, hdisj, _⟩ :=
    adjoin_sq_galois_and_linearDisjoint_of_notMem K hβ_alg hnotMem
  refine ⟨D, β, skolemDiscrim_pos S a k t, hβ, hindep.not_isSquare t, hfin2, hgal, hdisj,
    fun p _ hpS => ?_⟩
  have hsplit := padicQuadSplits_of_modEq p (ha p hpS)
    (skolemDiscrim_modEq S a k t hpS (hS p hpS))
  exact ⟨hsplit, hsplit.splits_padic⟩

/-- **Concrete Totally Real Specialization over `Ω = ℝ` via `Real.sqrt`.** -/
theorem exists_real_disjoint_quad_skolem_split
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a : ℕ → ℤ) (ha : ∀ p ∈ S, ¬ (p : ℤ) ∣ a p) (k : ℕ → ℕ)
    (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] :
    ∃ D : ℕ, 0 < D ∧ ¬ IsSquare (D : ℚ) ∧
      Module.finrank ℚ (ℚ⟮Real.sqrt D⟯ : IntermediateField ℚ ℝ) = 2 ∧
      IsGalois ℚ (ℚ⟮Real.sqrt D⟯ : IntermediateField ℚ ℝ) ∧
      (ℚ⟮Real.sqrt D⟯ : IntermediateField ℚ ℝ).LinearDisjoint K ∧
      (ℚ⟮Real.sqrt D⟯ : IntermediateField ℚ ℝ) ⊓ K = ⊥ ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∈ S →
        PadicQuadSplits p D (a p) (k p) ∧ ((X : ℚ_[p][X]) ^ 2 - C (D : ℚ_[p])).Splits) := by
  have hR : ∀ n : ℕ, 0 < n → ∃ β : ℝ, β ^ 2 = (n : ℝ) := fun n _ =>
    ⟨Real.sqrt n, Real.sq_sqrt (Nat.cast_nonneg n)⟩
  obtain ⟨D, β, hD_pos, hβ, hnot_sq, hfin2, hgal, hdisj, hpadic⟩ :=
    exists_disjoint_quad_skolem_split hR S hS a ha k K
  have hsqrt_sq : (Real.sqrt D) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
  have hadj_eq : (ℚ⟮Real.sqrt D⟯ : IntermediateField ℚ ℝ) = ℚ⟮β⟯ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsqrt_sq.trans hβ.symm) with rfl | hneg
    · rfl
    · rw [hneg]
      refine le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr
        (neg_mem (IntermediateField.mem_adjoin_simple_self ℚ β)))
        (IntermediateField.adjoin_simple_le_iff.mpr ?_)
      simpa using neg_mem (IntermediateField.mem_adjoin_simple_self ℚ (-β))
  refine ⟨D, hD_pos, hnot_sq, ?_⟩
  rw [hadj_eq]
  exact ⟨hfin2, hgal, hdisj, hdisj.inf_eq_bot, hpadic⟩

/-- **Concrete Algebraic-Closure Specialization over `Ω = AlgebraicClosure ℚ`.** -/
theorem exists_algClosure_disjoint_quad_skolem_split
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a : ℕ → ℤ) (ha : ∀ p ∈ S, ¬ (p : ℤ) ∣ a p) (k : ℕ → ℕ)
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K] :
    ∃ (D : ℕ) (β : AlgebraicClosure ℚ), 0 < D ∧ β ^ 2 = (D : AlgebraicClosure ℚ) ∧
      Module.finrank ℚ (ℚ⟮β⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) = 2 ∧
      IsGalois ℚ (ℚ⟮β⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) ∧
      (ℚ⟮β⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)).LinearDisjoint K ∧
      (ℚ⟮β⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) ⊓ K = ⊥ ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∈ S →
        PadicQuadSplits p D (a p) (k p) ∧ ((X : ℚ_[p][X]) ^ 2 - C (D : ℚ_[p])).Splits) := by
  have hAlg : ∀ n : ℕ, 0 < n → ∃ β : AlgebraicClosure ℚ, β ^ 2 = (n : AlgebraicClosure ℚ) :=
    fun n _ => IsAlgClosed.exists_pow_nat_eq (n : AlgebraicClosure ℚ) (by norm_num : 0 < 2)
  obtain ⟨D, β, hD_pos, hβ, _, hfin2, hgal, hdisj, hpadic⟩ :=
    exists_disjoint_quad_skolem_split hAlg S hS a ha k K
  exact ⟨D, β, hD_pos, hβ, hfin2, hgal, hdisj, hdisj.inf_eq_bot, hpadic⟩

/-- **Iterated `2^m`-Degree Multiquadratic Abelian Galois Tower Moret-Bailly Theorem over `ℚ`.**
For any `m : ℕ`, finite prime set `S`, unit targets `a`, precisions `k`, and finite-dimensional
`K : IntermediateField ℚ Ω`, there exist `D : Fin m → ℕ` and `β : Fin m → Ω` generating an abelian
Galois multiquadratic extension `M = IntermediateField.adjoin ℚ (Set.range β)` of degree `2 ^ m`
linearly disjoint from `K`, with `D` square-class independent over `ℚ` and every `X ^ 2 - D i`
splitting in `ℚ_[p]` with prescribed mod-`p^(k p + 1)` root at each `p ∈ S`. -/
theorem exists_disjoint_multiquad_tower_skolem_split {Ω : Type*} [Field Ω] [CharZero Ω]
    (hΩ : ∀ D : ℕ, 0 < D → ∃ β : Ω, β ^ 2 = (D : Ω))
    (m : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a : ℕ → ℤ) (ha : ∀ p ∈ S, ¬ (p : ℤ) ∣ a p) (k : ℕ → ℕ)
    (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] :
    ∃ (D : Fin m → ℕ) (β : Fin m → Ω),
      (∀ i : Fin m, 0 < D i ∧ β i ^ 2 = (D i : Ω)) ∧
      IsSqClassIndep (fun i : Fin m => (D i : ℚ)) ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range β)) = 2 ^ m ∧
      IsAbelianGalois ℚ (IntermediateField.adjoin ℚ (Set.range β)) ∧
      (IntermediateField.adjoin ℚ (Set.range β)).LinearDisjoint K ∧
      Module.finrank ℚ ((IntermediateField.adjoin ℚ (Set.range β) ⊔ K) :
        IntermediateField ℚ Ω) = 2 ^ m * Module.finrank ℚ K ∧
      (∀ (i : Fin m) (p : ℕ) [Fact p.Prime], p ∈ S →
        PadicQuadSplits p (D i) (a p) (k p) ∧
          ((X : ℚ_[p][X]) ^ 2 - C (D i : ℚ_[p])).Splits) := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, isSqClassIndep_of_isEmpty _, ?_,
      TauCeti.Multiquadratic.isAbelianGalois (d := Fin.elim0) (fun i => i.elim0), ?_, ?_,
      fun i => i.elim0⟩
    · rw [Set.range_eq_empty, IntermediateField.adjoin_empty, pow_zero]
      exact IntermediateField.finrank_bot
    · rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
      exact IntermediateField.LinearDisjoint.bot_left ℚ Ω K
    · rw [Set.range_eq_empty, IntermediateField.adjoin_empty, bot_sup_eq, pow_zero, one_mul]
  | succ m ih =>
    obtain ⟨D₀, β₀, hDβ₀, hindep₀, hdeg₀, _, _, hsup₀, hpadic₀⟩ := ih
    set M₀ : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ (Set.range β₀)
    have _ : FiniteDimensional ℚ M₀ :=
      TauCeti.Multiquadratic.finiteDimensional_adjoin_range (d := fun i => (D₀ i : ℚ))
        (fun i => by simpa using (hDβ₀ i).2)
    have _ : FiniteDimensional ℚ ((M₀ ⊔ K) : IntermediateField ℚ Ω) :=
      IntermediateField.finiteDimensional_sup M₀ K
    obtain ⟨D_last, β_last, hD_pos, hβ_sq, _, hfin2_last, _, hdisj_last, hpadic_last⟩ :=
      exists_disjoint_quad_skolem_split hΩ S hS a ha k (M₀ ⊔ K)
    have hinf_last := hdisj_last.inf_eq_bot
    set D : Fin (m + 1) → ℕ := Fin.snoc D₀ D_last
    set β : Fin (m + 1) → Ω := Fin.snoc β₀ β_last
    have hDβ : ∀ i : Fin (m + 1), 0 < D i ∧ β i ^ 2 = (D i : Ω) :=
      Fin.lastCases ⟨by simpa [D] using hD_pos, by simpa [β, D] using hβ_sq⟩
        (fun j => by simpa [D, β] using hDβ₀ j)
    have hrange_eq : Set.range β = Set.range β₀ ∪ {β_last} := by
      ext x
      simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩
        exact Fin.lastCases (Or.inr (by simp [β])) (fun j => Or.inl ⟨j, by simp [β]⟩) i
      · rintro (⟨j, rfl⟩ | rfl)
        · exact ⟨j.castSucc, by simp [β]⟩
        · exact ⟨Fin.last m, by simp [β]⟩
    set M : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ (Set.range β)
    have hM_sup : M = M₀ ⊔ ℚ⟮β_last⟯ := by
      change IntermediateField.adjoin ℚ (Set.range β) = _
      rw [hrange_eq, IntermediateField.adjoin_union]
    have hnot_M₀ : β_last ∉ M₀ := by
      intro hm₀
      have hle : (ℚ⟮β_last⟯ : IntermediateField ℚ Ω) ≤ M₀ ⊔ K :=
        IntermediateField.adjoin_simple_le_iff.mpr ((le_sup_left : M₀ ≤ M₀ ⊔ K) hm₀)
      have hbot : (ℚ⟮β_last⟯ : IntermediateField ℚ Ω) = ⊥ := inf_eq_left.mpr hle ▸ hinf_last
      rw [hbot, IntermediateField.finrank_bot] at hfin2_last
      omega
    have hdeg_M : Module.finrank ℚ M = 2 ^ (m + 1) := by
      rw [hM_sup, M₀.finrank_sup_adjoin_simple_eq_mul_two (hβ_sq ▸ M₀.natCast_mem D_last)
        hnot_M₀, hdeg₀, pow_succ]
    have hindep : IsSqClassIndep (fun i : Fin (m + 1) => (D i : ℚ)) := by
      intro s hs_ne ⟨c, hc⟩
      obtain ⟨s₀ | s₀, rfl⟩ := (finsetFinSuccEquiv m).surjective s
      · obtain ⟨i, hi⟩ := hs_ne
        obtain ⟨j, hj, _⟩ := Finset.mem_map.mp hi
        apply hindep₀ s₀ ⟨j, hj⟩
        simp only [finsetFinSuccEquiv, Equiv.coe_fn_mk, Finset.prod_map] at hc
        change (∏ u ∈ s₀, (D u.castSucc : ℚ)) = c * c at hc
        simp only [D, Fin.snoc_castSucc] at hc
        exact ⟨c, hc⟩
      · have hnot_in : Fin.last m ∉ s₀.map Fin.castSuccEmb := fun hm => by
          obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hm
          exact (Fin.castSucc_lt_last j).ne hj
        set Pβ : Ω := subsetProd β₀ s₀
        have hPβ_mem : Pβ ∈ M₀ := subsetProd_mem_adjoin_range β₀ s₀
        have hPβ_sq : Pβ ^ 2 = ∏ j ∈ s₀, (D₀ j : Ω) :=
          (subsetProd_sq β₀ s₀).trans (Finset.prod_congr rfl fun j _ => (hDβ₀ j).2)
        have hPβ_ne : Pβ ≠ 0 := fun h0 => by
          have hprod0 : (∏ j ∈ s₀, (D₀ j : Ω)) = 0 := by
            rw [← hPβ_sq, h0, zero_pow (by norm_num)]
          obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod0
          exact (Nat.cast_ne_zero.mpr (hDβ₀ j).1.ne') hj0
        have hprod_sq : (β_last * Pβ) ^ 2 = (c : Ω) ^ 2 := by
          have hc_Ω : (∏ i ∈ finsetFinSuccEquiv m (Sum.inr s₀), (D i : Ω)) = (c : Ω) ^ 2 := by
            simpa [sq] using congrArg (algebraMap ℚ Ω) hc
          simp only [finsetFinSuccEquiv, Equiv.coe_fn_mk, Finset.prod_insert hnot_in,
            Finset.prod_map] at hc_Ω
          change (D (Fin.last m) : Ω) * (∏ j ∈ s₀, (D j.castSucc : Ω)) = (c : Ω) ^ 2 at hc_Ω
          simp only [D, Fin.snoc_last, Fin.snoc_castSucc] at hc_Ω
          rw [mul_pow, hβ_sq, hPβ_sq, hc_Ω]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with hprod_c | hprod_c
        · exact hnot_M₀ (((eq_div_iff hPβ_ne).mpr hprod_c) ▸
            div_mem (M₀.algebraMap_mem c) hPβ_mem)
        · exact hnot_M₀ (((eq_div_iff hPβ_ne).mpr hprod_c) ▸
            div_mem (neg_mem (M₀.algebraMap_mem c)) hPβ_mem)
    have _ : FiniteDimensional ℚ M :=
      TauCeti.Multiquadratic.finiteDimensional_adjoin_range (d := fun i => (D i : ℚ))
        (fun i => by simpa using (hDβ i).2)
    have hsup_deg : Module.finrank ℚ ((M ⊔ K) : IntermediateField ℚ Ω) =
        2 ^ (m + 1) * Module.finrank ℚ K := by
      have hsup_eq : (M ⊔ K : IntermediateField ℚ Ω) = ℚ⟮β_last⟯ ⊔ (M₀ ⊔ K) := by
        rw [hM_sup, sup_assoc, sup_left_comm M₀ ℚ⟮β_last⟯ K]
      rw [hsup_eq, hdisj_last.finrank_sup, hfin2_last, hsup₀, pow_succ']
      ring
    have hdisj_M : M.LinearDisjoint K :=
      IntermediateField.LinearDisjoint.of_finrank_sup (by rw [hsup_deg, hdeg_M])
    refine ⟨D, β, hDβ, hindep, hdeg_M,
      TauCeti.Multiquadratic.isAbelianGalois (d := fun i => (D i : ℚ))
        (fun i => by simpa using (hDβ i).2),
      hdisj_M, hsup_deg, fun i p _ hpS => ?_⟩
    exact Fin.lastCases (by simpa [D] using hpadic_last p hpS)
      (fun j => by simpa [D] using hpadic₀ j p hpS) i

/-- **Totally Real `2^m`-Degree Multiquadratic Tower Specialization over `Ω = ℝ`.** -/
theorem exists_real_disjoint_multiquad_tower_skolem_split
    (m : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a : ℕ → ℤ) (ha : ∀ p ∈ S, ¬ (p : ℤ) ∣ a p) (k : ℕ → ℕ)
    (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] :
    ∃ (D : Fin m → ℕ) (β : Fin m → ℝ),
      (∀ i : Fin m, 0 < D i ∧ β i ^ 2 = (D i : ℝ)) ∧
      IsSqClassIndep (fun i : Fin m => (D i : ℚ)) ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range β)) = 2 ^ m ∧
      IsAbelianGalois ℚ (IntermediateField.adjoin ℚ (Set.range β)) ∧
      (IntermediateField.adjoin ℚ (Set.range β)).LinearDisjoint K ∧
      (IntermediateField.adjoin ℚ (Set.range β)) ⊓ K = ⊥ ∧
      (∀ (i : Fin m) (p : ℕ) [Fact p.Prime], p ∈ S →
        PadicQuadSplits p (D i) (a p) (k p) ∧
          ((X : ℚ_[p][X]) ^ 2 - C (D i : ℚ_[p])).Splits) := by
  have hR : ∀ n : ℕ, 0 < n → ∃ β : ℝ, β ^ 2 = (n : ℝ) := fun n _ =>
    ⟨Real.sqrt n, Real.sq_sqrt (Nat.cast_nonneg n)⟩
  obtain ⟨D, β, hDβ, hindep, hdeg, hgal, hdisj, _, hpadic⟩ :=
    exists_disjoint_multiquad_tower_skolem_split hR m S hS a ha k K
  exact ⟨D, β, hDβ, hindep, hdeg, hgal, hdisj, hdisj.inf_eq_bot, hpadic⟩

/-! ### Concrete Arithmetic Splitting Extensions and Sharpness Counterexamples -/

/-- The concrete pair `![5, 7]` is `𝔽₂`-square-class independent over `ℚ` via `![5, 7]`. -/
theorem isSqClassIndep_five_seven :
    IsSqClassIndep (![(5 : ℚ), 7] : Fin 2 → ℚ) := by
  have heq : (![(5 : ℚ), 7] : Fin 2 → ℚ) = fun i => ((![5, 7] : Fin 2 → ℕ) i : ℚ) := by
    ext i
    fin_cases i
    · norm_num
    · norm_num
  rw [heq]
  exact isSqClassIndep_rat_of_triangular_primes (p := ![5, 7])
    (by decide) (by decide) (by decide) (by decide)

/-- The concrete triple `![2, 3, 15]` is `𝔽₂`-square-class independent over `ℚ` via `![2, 3, 5]`. -/
theorem isSqClassIndep_two_three_fifteen :
    IsSqClassIndep (![(2 : ℚ), 3, 15] : Fin 3 → ℚ) := by
  have heq : (![(2 : ℚ), 3, 15] : Fin 3 → ℚ) = fun i => ((![2, 3, 15] : Fin 3 → ℕ) i : ℚ) := by
    ext i
    fin_cases i
    · norm_num
    · norm_num
    · norm_num
  rw [heq]
  exact isSqClassIndep_rat_of_triangular_primes (p := ![2, 3, 5])
    (by decide) (by decide) (by decide) (by decide)

/-- Concrete `{7, 17}`-splitting extension `ℚ⟮Real.sqrt 15⟯` linearly disjoint from `ℚ(√2, √3)`. -/
theorem real_sqrt_fifteen_disjoint_and_splits_seven_seventeen :
    have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    have _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    Module.finrank ℚ (ℚ⟮Real.sqrt 15⟯ : IntermediateField ℚ ℝ) = 2 ∧
      IsGalois ℚ (ℚ⟮Real.sqrt 15⟯ : IntermediateField ℚ ℝ) ∧
      (ℚ⟮Real.sqrt 15⟯ : IntermediateField ℚ ℝ).LinearDisjoint
        (IntermediateField.adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ)) ∧
      PadicQuadSplits 7 15 1 0 ∧ PadicQuadSplits 17 15 7 0 := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  let α : Fin 3 → ℝ := ![Real.sqrt 2, Real.sqrt 3, Real.sqrt 15]
  let d : Fin 3 → ℚ := ![(2 : ℚ), 3, 15]
  have hα : ∀ i : Fin 3, (α i) ^ 2 = algebraMap ℚ ℝ (d i) := fun i => by
    fin_cases i
    · exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    · exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    · exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)
  have hset : (Set.range fun j : Fin 2 => α j.castSucc) = {Real.sqrt 2, Real.sqrt 3} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨j, hj⟩ => ?_, fun hx => hx.elim (fun h => ⟨0, h.symm⟩) (fun h => ⟨1, h.symm⟩)⟩
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm
  have hnot_adjoin : Real.sqrt 15 ∉
      IntermediateField.adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ) :=
    hset ▸ last_notMem_adjoin_castSucc isSqClassIndep_two_three_fifteen hα
  obtain ⟨hfin2, hgal, hdisj, _⟩ := adjoin_sq_galois_and_linearDisjoint_of_notMem
    (IntermediateField.adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ))
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)) hnot_adjoin
  exact ⟨hfin2, hgal, hdisj,
    padicQuadSplits_of_odd_modEq 7 (by decide) (by decide) (by decide),
    padicQuadSplits_of_odd_modEq 17 (by decide) (by decide) (by decide)⟩

/-- Concrete `{2, 7}`-splitting extension `ℚ⟮Real.sqrt 65⟯` linearly disjoint from `ℚ(√2)`. -/
theorem real_sqrt_sixtyFive_disjoint_and_splits_two_seven :
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    Module.finrank ℚ (ℚ⟮Real.sqrt 65⟯ : IntermediateField ℚ ℝ) = 2 ∧
      (ℚ⟮Real.sqrt 65⟯ : IntermediateField ℚ ℝ).LinearDisjoint
        (ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) ∧
      PadicQuadSplits 2 65 1 0 ∧ PadicQuadSplits 7 65 3 0 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let d : Fin 2 → ℚ := fun i => ((![2, 65] : Fin 2 → ℕ) i : ℚ)
  let α : Fin 2 → ℝ := ![Real.sqrt 2, Real.sqrt 65]
  have hd_indep : IsSqClassIndep d := isSqClassIndep_rat_of_triangular_primes (p := ![2, 5])
    (by decide) (by decide) (by decide) (by decide)
  have hα : ∀ i : Fin 2, (α i) ^ 2 = algebraMap ℚ ℝ (d i) := fun i => by
    fin_cases i
    · simp [α, d]
    · simp [α, d]
  have hset : (Set.range fun j : Fin 1 => α j.castSucc) = {Real.sqrt 2} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨j, hj⟩ => by fin_cases j
                             exact hj.symm, fun hx => ⟨0, hx.symm⟩⟩
  have hnot_mem : Real.sqrt 65 ∉ (ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) :=
    hset ▸ last_notMem_adjoin_castSucc hd_indep hα
  obtain ⟨hfin2, _, hdisj, _⟩ := adjoin_sq_galois_and_linearDisjoint_of_notMem
    (ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 65)) hnot_mem
  exact ⟨hfin2, hdisj, padicQuadSplits_of_modEq 2 (by decide) (by decide),
    padicQuadSplits_of_odd_modEq 7 (by decide) (by decide) (by decide)⟩

/-- **Sharpness Counterexample 1 (`v_p(D) = 1` local uniformizer obstruction in `ℚ_[p]`).** -/
theorem irreducible_and_not_splits_padic_of_dvd_not_sq_dvd (p : ℕ) [Fact p.Prime]
    {D : ℤ} (hdvd : (p : ℤ) ∣ D) (hnot_sq : ¬ (p : ℤ) ^ 2 ∣ D) :
    (∀ y : ℚ_[p], y ^ 2 ≠ (D : ℚ_[p])) ∧
      Irreducible ((X : ℚ_[p][X]) ^ 2 - C (D : ℚ_[p])) ∧
      ¬ ((X : ℚ_[p][X]) ^ 2 - C (D : ℚ_[p])).Splits := by
  obtain ⟨m, hm⟩ := hdvd
  have hm_not_dvd : ¬ (p : ℤ) ∣ m := fun hpm => hnot_sq (hm ▸ sq (p : ℤ) ▸ mul_dvd_mul_left _ hpm)
  have hno_root : ∀ y : ℚ_[p], y ^ 2 ≠ (D : ℚ_[p]) := fun y hy => by
    have hD_val : ((D : ℚ_[p])).valuation = 1 := by
      have hcast : (D : ℚ_[p]) = (p : ℚ_[p]) ^ (1 : ℕ) * (m : ℚ_[p]) := by
        rw [pow_one]
        exact_mod_cast hm
      rw [hcast]
      exact_mod_cast Padic.valuation_p_pow_mul_intCast 1 hm_not_dvd
    have hy_ne : y ≠ 0 := fun h0 => hnot_sq
      ((Int.cast_eq_zero.mp (by rw [h0, zero_pow (by norm_num)] at hy
                                exact hy.symm)) ▸ dvd_zero _)
    have hy_val : (y ^ 2).valuation = 2 * y.valuation := by
      rw [sq, Padic.valuation_mul hy_ne hy_ne]
      ring
    rw [hy, hD_val] at hy_val
    omega
  have hirr : Irreducible ((X : ℚ_[p][X]) ^ 2 - C (D : ℚ_[p])) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two hno_root
  refine ⟨hno_root, hirr, fun hsp => ?_⟩
  have hdeg2 : ((X : ℚ_[p][X]) ^ 2 - C (D : ℚ_[p])).natDegree = 2 :=
    natDegree_X_pow_sub_C (D : ℚ_[p])
  have hdeg1 := hsp.natDegree_eq_one_of_irreducible hirr
  omega

/-- **Concrete `p = 3`, `D ≡ 3 [ZMOD 9]` Sharpness Obstruction over `ℚ_[3]`.** -/
theorem not_splits_padic_three_of_modEq_nine {D : ℤ} (hmod : D ≡ 3 [ZMOD 9]) :
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    (∀ y : ℚ_[3], y ^ 2 ≠ (D : ℚ_[3])) ∧
      Irreducible ((X : ℚ_[3][X]) ^ 2 - C (D : ℚ_[3])) ∧
      ¬ ((X : ℚ_[3][X]) ^ 2 - C (D : ℚ_[3])).Splits := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨q, hq⟩ : (9 : ℤ) ∣ (D - 3) := hmod.symm.dvd
  exact irreducible_and_not_splits_padic_of_dvd_not_sq_dvd 3
    ⟨3 * q + 1, by omega⟩ (fun ⟨r, hr⟩ => by omega)

/-- **Sharpness Counterexample 2 (Archimedean signature compatibility at `∞` over `ℝ`).** -/
theorem splits_real_X_sq_sub_C_iff_nonneg (D : ℤ) :
    ((X : ℝ[X]) ^ 2 - C (D : ℝ)).Splits ↔ 0 ≤ D := by
  refine ⟨fun hsp => ?_, fun hnonneg => ?_⟩
  · by_contra hlt
    push Not at hlt
    have hno_root : ∀ y : ℝ, y ^ 2 ≠ (D : ℝ) := fun y hy => by
      have h1 : (0 : ℝ) ≤ y ^ 2 := sq_nonneg y
      have h2 : (D : ℝ) < 0 := Int.cast_lt_zero.mpr hlt
      linarith
    have hirr := irreducible_X_pow_sub_C_of_prime Nat.prime_two hno_root
    have hdeg2 : ((X : ℝ[X]) ^ 2 - C (D : ℝ)).natDegree = 2 := natDegree_X_pow_sub_C (D : ℝ)
    have hdeg1 := hsp.natDegree_eq_one_of_irreducible hirr
    omega
  · set s : ℝ := Real.sqrt D
    have hsqrt : s ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hnonneg)
    have hfac : ((X : ℝ[X]) ^ 2 - C (D : ℝ)) = (X - C s) * (X - C (-s)) := by
      rw [← hsqrt, C_pow, map_neg]
      ring
    exact hfac ▸ (Splits.X_sub_C s).mul (Splits.X_sub_C (-s))

/-- Mutual incompatibility of totally real positivity (`0 < D`) and imaginary archimedean
irreducibility (`¬ Splits` over `ℝ`). -/
theorem not_pos_and_not_splits_real (D : ℤ) :
    ¬ (0 < D ∧ ¬ ((X : ℝ[X]) ^ 2 - C (D : ℝ)).Splits) :=
  fun ⟨hpos, hnot_sp⟩ => hnot_sp ((splits_real_X_sq_sub_C_iff_nonneg D).mpr hpos.le)

end NumberTheory.GaloisRepresentations.SkolemSplitField
