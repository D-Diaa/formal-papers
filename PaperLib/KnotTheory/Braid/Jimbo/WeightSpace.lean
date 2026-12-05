module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo
public import TauCeti.KnotTheory.Jimbo.ReducedTrace
import Mathlib.Tactic.Module

/-!
# Weight Spaces, Functoriality, and Hecke Spectral Idempotents for the Jimbo Representation

Multiset weight spaces, order-isomorphism covariance, scalar base change, quadratic spectral
idempotents, monochromatic writhe characters, elementary crossing triviality criteria, and rank-`0`
and rank-`1` trace evaluations for Jimbo's `R`-matrix representation `TauCeti.KnotTheory.jimbo`
on `(Fin n → ι) →₀ R` and its Turaev-enhanced Markov traces
`TauCeti.KnotTheory.jimboWeightedTrace`, `TauCeti.MarkovBraid.jimboTrace`, and
`TauCeti.MarkovBraid.jimboReducedTrace`, proved under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.wordWeight`: colour-content multiset of a word `w : Fin n → ι`.
* `PaperLib.KnotTheory.jimboWeightSpace`: `m`-weight `Submodule R ((Fin n → ι) →₀ R)`.
* `PaperLib.KnotTheory.jimboOrderCongr`: linear equivalence
  `(Fin n → ι) →₀ R ≃ₗ[R] (Fin n → κ) →₀ R` induced by an order isomorphism `e : ι ≃o κ`.
* `PaperLib.KnotTheory.jimboSymIdempotent`: `q`-symmetric spectral operator
  `u⁻¹ • (R_{j,k}(q) + q⁻¹ • 1)`.
* `PaperLib.KnotTheory.jimboAntisymIdempotent`: `q`-antisymmetric spectral operator
  `-u⁻¹ • (R_{j,k}(q) - q • 1)`.

## Main results

* **Multiset weight spaces**: `PaperLib.KnotTheory.card_wordWeight`,
  `PaperLib.KnotTheory.count_wordWeight`, `PaperLib.KnotTheory.wordWeight_comp_equiv`,
  `PaperLib.KnotTheory.wordWeight_const`, `PaperLib.KnotTheory.prod_map_wordWeight`,
  `PaperLib.KnotTheory.mem_jimboWeightSpace`, `PaperLib.KnotTheory.single_mem_jimboWeightSpace`,
  `PaperLib.KnotTheory.iSup_jimboWeightSpace_eq_top`,
  `PaperLib.KnotTheory.iSupIndep_jimboWeightSpace`,
  `PaperLib.KnotTheory.exists_ne_zero_mem_jimboWeightSpace`,
  `PaperLib.KnotTheory.exists_not_mem_jimboWeightSpace`.
* **Functoriality and base change**: `PaperLib.KnotTheory.jimboGenerator_self`,
  `PaperLib.KnotTheory.jimboGenerator_self_apply`, `PaperLib.KnotTheory.jimboOrderCongr_single`,
  `PaperLib.KnotTheory.jimboOrderCongr_apply`, `PaperLib.KnotTheory.jimboOrderCongr_symm`,
  `PaperLib.KnotTheory.jimboOrderCongr_refl`, `PaperLib.KnotTheory.jimboOrderCongr_trans`,
  `PaperLib.KnotTheory.jimboOrderCongr_jimboGenerator`,
  `PaperLib.KnotTheory.jimboOrderCongr_conj_jimboGenerator`,
  `PaperLib.KnotTheory.jimboOrderCongr_heckeJimbo`,
  `PaperLib.KnotTheory.jimboOrderCongr_conj_heckeJimbo`,
  `PaperLib.KnotTheory.jimboOrderCongr_jimbo`, `PaperLib.KnotTheory.jimboOrderCongr_conj_jimbo`,
  `PaperLib.KnotTheory.map_jimboWeight_unitsMap`, `PaperLib.KnotTheory.map_jimboWeight`,
  `PaperLib.KnotTheory.mapRange_jimboEnhancement_unitsMap`,
  `PaperLib.KnotTheory.mapRange_jimboEnhancement`,
  `PaperLib.KnotTheory.mapRange_jimboGenerator_unitsMap`,
  `PaperLib.KnotTheory.mapRange_jimboGenerator`, `PaperLib.KnotTheory.mapRange_jimbo_unitsMap`,
  `PaperLib.KnotTheory.mapRange_jimbo`, `PaperLib.KnotTheory.map_jimbo_single_apply_unitsMap`,
  `PaperLib.KnotTheory.map_jimbo_single_apply`,
  `PaperLib.KnotTheory.map_jimboWeightedTrace_unitsMap`,
  `PaperLib.KnotTheory.map_jimboWeightedTrace`,
  `PaperLib.MarkovBraid.map_jimboTrace_unitsMap`, `PaperLib.MarkovBraid.map_jimboTrace`.
* **Spectral idempotents**: `PaperLib.KnotTheory.jimboGenerator_sub_mul_add_inv`,
  `PaperLib.KnotTheory.jimboGenerator_add_inv_mul_sub`,
  `PaperLib.KnotTheory.jimboGenerator_single_of_eq`,
  `PaperLib.KnotTheory.jimboGenerator_symEigenvector`,
  `PaperLib.KnotTheory.jimboGenerator_antisymEigenvector`,
  `PaperLib.KnotTheory.jimboSymIdempotent_apply`,
  `PaperLib.KnotTheory.jimboAntisymIdempotent_apply`,
  `PaperLib.KnotTheory.jimboSymIdempotent_add_jimboAntisymIdempotent`,
  `PaperLib.KnotTheory.jimboSymIdempotent_mul_jimboAntisymIdempotent`,
  `PaperLib.KnotTheory.jimboAntisymIdempotent_mul_jimboSymIdempotent`,
  `PaperLib.KnotTheory.jimboSymIdempotent_mul_self`,
  `PaperLib.KnotTheory.isIdempotentElem_jimboSymIdempotent`,
  `PaperLib.KnotTheory.jimboAntisymIdempotent_mul_self`,
  `PaperLib.KnotTheory.isIdempotentElem_jimboAntisymIdempotent`,
  `PaperLib.KnotTheory.jimboGenerator_eq_sub_idempotents`,
  `PaperLib.KnotTheory.jimboGenerator_add_sub_eq_sub_idempotents`,
  `PaperLib.KnotTheory.jimboUnit_inv_val_eq_sub_idempotents`,
  `PaperLib.KnotTheory.jimboSymIdempotent_ne_zero_and_jimboAntisymIdempotent_ne_zero`.
* **Weight invariance, monochromatic character, triviality, and ranks `0, 1`**:
  `PaperLib.KnotTheory.jimboGenerator_mem_jimboWeightSpace`,
  `PaperLib.KnotTheory.heckeJimbo_mem_jimboWeightSpace`,
  `PaperLib.KnotTheory.jimbo_mem_jimboWeightSpace`,
  `PaperLib.KnotTheory.jimbo_inv_mem_jimboWeightSpace`,
  `PaperLib.KnotTheory.jimbo_mem_jimboWeightSpace_iff`,
  `PaperLib.KnotTheory.jimboEnhancement_eq_smul_of_mem_jimboWeightSpace`,
  `PaperLib.KnotTheory.jimbo_single_const`, `PaperLib.KnotTheory.val_jimbo_sigma_eq_one_iff`,
  `PaperLib.KnotTheory.jimbo_sigma_eq_one_iff`,
  `PaperLib.KnotTheory.jimboWeightedTrace_zero_colors_zero`,
  `PaperLib.KnotTheory.jimboWeightedTrace_zero_colors_succ`,
  `PaperLib.KnotTheory.jimboWeightedTrace_zero_colors`,
  `PaperLib.KnotTheory.jimboWeightedTrace_one_color`,
  `PaperLib.MarkovBraid.jimboTrace_zero_colors`,
  `PaperLib.MarkovBraid.jimboReducedTrace_zero_colors`,
  `PaperLib.MarkovBraid.jimboTrace_one_color`,
  `PaperLib.MarkovBraid.jimboReducedTrace_one_color`.

## References

* M. Jimbo, *A q-analogue of U(gl(N+1)), Hecke algebra, and the Yang-Baxter equation*,
  Letters in Mathematical Physics (1986), doi:10.1007/bf00400222.
* V. G. Turaev, *The Yang-Baxter equation and invariants of links*, Inventiones mathematicae
  (1988), doi:10.1007/bf01393746.
* C. Kassel, *Quantum groups*, Graduate Texts in Mathematics, vol. 155, Springer-Verlag,
  New York, 1995, ISBN 0-387-94370-6, doi:10.1007/978-1-4612-0783-2, MR1321145.
-/

public section

open Function Finsupp
open scoped BigOperators

namespace PaperLib.KnotTheory

open TauCeti TauCeti.KnotTheory

/-! ### Multiset weight spaces -/

section WordWeight
variable {ι : Type*} {n : ℕ}

/-- The colour-content multiset of a word `w : Fin n → ι`, counted with multiplicity. -/
def wordWeight (w : Fin n → ι) : Multiset ι := (Finset.univ : Finset (Fin n)).val.map w

/-- Defining equation for `PaperLib.KnotTheory.wordWeight`. -/
theorem wordWeight_def (w : Fin n → ι) :
    wordWeight w = (Finset.univ : Finset (Fin n)).val.map w := (rfl)

/-- The colour-content multiset of a word of length `n` has cardinality `n`. -/
@[simp, grind =]
theorem card_wordWeight (w : Fin n → ι) : (wordWeight w).card = n := by simp [wordWeight_def]

/-- Multiplicity of colour `a` in `wordWeight w` equals the number of strands carrying `a`. -/
theorem count_wordWeight [DecidableEq ι] (w : Fin n → ι) (a : ι) :
    (wordWeight w).count a = (Finset.univ.filter fun i : Fin n ↦ w i = a).card := by
  rw [wordWeight_def, Multiset.count_map]; simp only [Finset.card_def, Finset.filter_val, eq_comm]

/-- Permuting strand positions preserves the colour-content multiset of a word. -/
@[simp, grind =] theorem wordWeight_comp_equiv (e : Fin n ≃ Fin n) (w : Fin n → ι) :
    wordWeight (w ∘ e) = wordWeight w := by
  have he : (Finset.univ : Finset (Fin n)).val.map e = (Finset.univ : Finset (Fin n)).val :=
    congrArg Finset.val (Finset.map_univ_equiv e)
  rw [wordWeight_def, wordWeight_def, ← Multiset.map_map, he]

/-- The monochromatic word of length `n` and colour `a` has weight `Multiset.replicate n a`. -/
@[simp] theorem wordWeight_const (n : ℕ) (a : ι) :
    wordWeight (fun _ : Fin n ↦ a) = Multiset.replicate n a := by simp [wordWeight_def]

/-- Taking the product of `f` over `wordWeight w` equals the coordinatewise product over `Fin n`. -/
@[simp, grind =]
theorem prod_map_wordWeight {M : Type*} [CommMonoid M] (f : ι → M) (w : Fin n → ι) :
    ((wordWeight w).map f).prod = ∏ i : Fin n, f (w i) := by
  rw [wordWeight_def, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
end WordWeight

section WeightSpace
/-- The `m`-weight submodule of `(Fin n → ι) →₀ R`, supported on words of weight `m`. -/
def jimboWeightSpace (R : Type*) [Semiring R] {ι : Type*} (n : ℕ) (m : Multiset ι) :
    Submodule R ((Fin n → ι) →₀ R) :=
  Finsupp.supported R R {w : Fin n → ι | wordWeight w = m}

/-- Defining equation for `PaperLib.KnotTheory.jimboWeightSpace`. -/
theorem jimboWeightSpace_def (R : Type*) [Semiring R] {ι : Type*} (n : ℕ) (m : Multiset ι) :
    jimboWeightSpace R n m = Finsupp.supported R R {w : Fin n → ι | wordWeight w = m} := (rfl)

/-- Membership in `jimboWeightSpace R n m`: words of weight `≠ m` have zero coefficient. -/
@[grind =]
theorem mem_jimboWeightSpace {R : Type*} [Semiring R] {ι : Type*} {n : ℕ} {m : Multiset ι}
    {v : (Fin n → ι) →₀ R} :
    v ∈ jimboWeightSpace R n m ↔ ∀ w, wordWeight w ≠ m → v w = 0 := by
  simp [jimboWeightSpace_def, Finsupp.mem_supported']

/-- `single w c` lies in `jimboWeightSpace R n m` iff `c = 0` or `wordWeight w = m`. -/
@[simp, grind =] theorem single_mem_jimboWeightSpace {R : Type*} [Semiring R] {ι : Type*} {n : ℕ}
    {m : Multiset ι} {w : Fin n → ι} {c : R} :
    Finsupp.single w c ∈ jimboWeightSpace R n m ↔ c = 0 ∨ wordWeight w = m := by
  classical
  rw [mem_jimboWeightSpace]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hwm : wordWeight w = m
    · exact Or.inr hwm
    · exact Or.inl (by simpa using h w hwm)
  · rintro (rfl | rfl) u hu
    · simp
    · exact Finsupp.single_eq_of_ne fun h ↦ hu (h ▸ rfl)

/-- The multiset weight spaces span the entire `q`-tensor word module `(Fin n → ι) →₀ R`. -/
theorem iSup_jimboWeightSpace_eq_top (R : Type*) [Semiring R] {ι : Type*} (n : ℕ) :
    (⨆ m : Multiset ι, jimboWeightSpace R (ι := ι) n m) = ⊤ := by
  simp only [jimboWeightSpace_def, ← Finsupp.supported_iUnion]
  have hunion : (⋃ m : Multiset ι, {w : Fin n → ι | wordWeight w = m}) = Set.univ := by ext w; simp
  rw [hunion, Finsupp.supported_univ]

/-- The family `jimboWeightSpace R n` is independent, giving an internal direct-sum splitting. -/
theorem iSupIndep_jimboWeightSpace (R : Type*) [Semiring R] {ι : Type*} (n : ℕ) :
    iSupIndep (jimboWeightSpace R (ι := ι) n) := by
  intro m; rw [_root_.disjoint_iff]; ext v
  simp only [Submodule.mem_inf, Submodule.mem_bot]
  refine ⟨fun ⟨hvm, hvrest⟩ ↦ ?_, fun hv ↦ hv ▸ ⟨zero_mem _, zero_mem _⟩⟩
  have hle : (⨆ m' ≠ m, jimboWeightSpace R (ι := ι) n m') ≤
      Finsupp.supported R R {w : Fin n → ι | wordWeight w ≠ m} := by
    refine iSup₂_le fun m' hm' ↦ ?_
    rw [jimboWeightSpace_def]
    exact Finsupp.supported_mono fun w hw hwm ↦ hm' (hw.symm.trans hwm)
  have hvrest' := (Finsupp.mem_supported' R v).1 (hle hvrest)
  ext w
  by_cases hwm : wordWeight w = m
  · exact hvrest' w (by simp [hwm])
  · exact mem_jimboWeightSpace.1 hvm w hwm

/-- Non-vacuity witness: over a nontrivial semiring `R`, some weight space in `(Fin 2 → Fin 2) →₀ R`
contains a nonzero vector. -/
theorem exists_ne_zero_mem_jimboWeightSpace (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ (m : Multiset (Fin 2)) (v : (Fin 2 → Fin 2) →₀ R),
      v ≠ 0 ∧ v ∈ jimboWeightSpace R 2 m :=
  ⟨wordWeight (id : Fin 2 → Fin 2), Finsupp.single id 1, by simp, by simp⟩

/-- Non-tautology witness: over a nontrivial semiring `R`, `(Fin 2 → Fin 2) →₀ R` contains a vector
outside a weight space `jimboWeightSpace R 2 m`. -/
theorem exists_not_mem_jimboWeightSpace (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ (m : Multiset (Fin 2)) (v : (Fin 2 → Fin 2) →₀ R),
      v ∉ jimboWeightSpace R 2 m := by
  refine ⟨wordWeight (fun _ : Fin 2 ↦ (0 : Fin 2)), Finsupp.single (id : Fin 2 → Fin 2) 1, ?_⟩
  rw [single_mem_jimboWeightSpace]
  rintro (h1 | hwt)
  · exact one_ne_zero h1
  · have hcount := congrArg (Multiset.count (1 : Fin 2)) hwt
    rw [count_wordWeight, count_wordWeight] at hcount
    have hlhs : (Finset.univ.filter fun i : Fin 2 ↦ (id : Fin 2 → Fin 2) i = 1).card = 1 := by
      decide
    have hrhs : (Finset.univ.filter fun _ : Fin 2 ↦ (0 : Fin 2) = 1).card = 0 := by decide
    omega
end WeightSpace

/-! ### Same-strand action, order-isomorphism covariance, and scalar base change -/

section SameStrand
variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] {n : ℕ}

/-- On equal strand indices, `jimboGenerator q j j` acts as scalar multiplication by `q`. -/
@[simp, grind =] theorem jimboGenerator_self (q : Rˣ) (j : Fin n) :
    jimboGenerator (ι := ι) q j j = (q : R) • 1 := by ext w : 2; simp [jimboGenerator_single_one]

/-- Evaluation form of `jimboGenerator_self`: `jimboGenerator q j j v = (q : R) • v`. -/
theorem jimboGenerator_self_apply (q : Rˣ) (j : Fin n) (v : (Fin n → ι) →₀ R) :
    jimboGenerator q j j v = (q : R) • v := by simp
end SameStrand

section OrderCongrDefs
/-- Linear equivalence `(Fin n → ι) →₀ R ≃ₗ[R] (Fin n → κ) →₀ R` induced by `e : ι ≃o κ`. -/
noncomputable def jimboOrderCongr (R : Type*) [Semiring R] {ι κ : Type*} [LE ι] [LE κ] (n : ℕ)
    (e : ι ≃o κ) : ((Fin n → ι) →₀ R) ≃ₗ[R] ((Fin n → κ) →₀ R) :=
  Finsupp.domLCongr (Equiv.piCongrRight fun _ ↦ e.toEquiv)

/-- Defining equation for `PaperLib.KnotTheory.jimboOrderCongr`. -/
theorem jimboOrderCongr_def (R : Type*) [Semiring R] {ι κ : Type*} [LE ι] [LE κ] (n : ℕ)
    (e : ι ≃o κ) :
    jimboOrderCongr R n e = Finsupp.domLCongr (Equiv.piCongrRight fun _ ↦ e.toEquiv) := (rfl)

/-- `jimboOrderCongr R n e` sends a basis word `Finsupp.single w c` to
`Finsupp.single (e ∘ w) c`. -/
@[simp, grind =]
theorem jimboOrderCongr_single {R : Type*} [Semiring R] {ι κ : Type*} [LE ι] [LE κ] {n : ℕ}
    (e : ι ≃o κ) (w : Fin n → ι) (c : R) :
    jimboOrderCongr R n e (Finsupp.single w c) = Finsupp.single (e ∘ w) c := by
  rw [jimboOrderCongr_def, Finsupp.domLCongr_single]; rfl

/-- Coordinatewise evaluation of `jimboOrderCongr R n e v` at `u : Fin n → κ`. -/
@[simp, grind =]
theorem jimboOrderCongr_apply {R : Type*} [Semiring R] {ι κ : Type*} [LE ι] [LE κ] {n : ℕ}
    (e : ι ≃o κ) (v : (Fin n → ι) →₀ R) (u : Fin n → κ) :
    jimboOrderCongr R n e v u = v (e.symm ∘ u) := by
  rw [jimboOrderCongr_def, Finsupp.domLCongr_apply, Finsupp.domCongr_apply]; rfl

/-- The inverse of `jimboOrderCongr R n e` is `jimboOrderCongr R n e.symm`. -/
@[simp, grind =]
theorem jimboOrderCongr_symm (R : Type*) [Semiring R] {ι κ : Type*} [LE ι] [LE κ] (n : ℕ)
    (e : ι ≃o κ) : (jimboOrderCongr R n e).symm = jimboOrderCongr R n e.symm := by
  rw [jimboOrderCongr_def, jimboOrderCongr_def, Finsupp.domLCongr_symm]; rfl

/-- `jimboOrderCongr` sends `OrderIso.refl ι` to `LinearEquiv.refl`. -/
@[simp] theorem jimboOrderCongr_refl (R : Type*) [Semiring R] {ι : Type*} [LE ι] (n : ℕ) :
    jimboOrderCongr R n (OrderIso.refl ι) = LinearEquiv.refl R ((Fin n → ι) →₀ R) := by
  ext w : 2; simp

/-- `jimboOrderCongr` respects composition of order isomorphisms. -/
theorem jimboOrderCongr_trans (R : Type*) [Semiring R] {ι κ μ : Type*} [LE ι] [LE κ] [LE μ]
    (n : ℕ) (e : ι ≃o κ) (e' : κ ≃o μ) :
    jimboOrderCongr R n (e.trans e') =
      (jimboOrderCongr R n e).trans (jimboOrderCongr R n e') := by
  ext v u; simp [jimboOrderCongr_apply]; rfl
end OrderCongrDefs

section OrderCongrIntertwine
variable {R : Type*} [CommRing R] {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {n : ℕ}

/-- `jimboOrderCongr` intertwines `jimboGenerator q j k` along `e : ι ≃o κ`. -/
theorem jimboOrderCongr_jimboGenerator (e : ι ≃o κ) (q : Rˣ) (j k : Fin n)
    (v : (Fin n → ι) →₀ R) :
    jimboOrderCongr R n e (jimboGenerator q j k v) =
      jimboGenerator q j k (jimboOrderCongr R n e v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single w c =>
    rw [← smul_single_one, map_smul, map_smul, map_smul, map_smul, jimboOrderCongr_single,
      jimboGenerator_single_one, jimboGenerator_single_one]
    simp only [Function.comp_apply, e.injective.eq_iff, e.lt_iff_lt]
    split_ifs <;> simp [map_add, Function.comp_assoc]

/-- Conjugating `jimboGenerator q j k` by `jimboOrderCongr R n e` gives `jimboGenerator q j k`. -/
theorem jimboOrderCongr_conj_jimboGenerator (e : ι ≃o κ) (q : Rˣ) (j k : Fin n) :
    (jimboOrderCongr R n e).toLinearMap ∘ₗ jimboGenerator q j k ∘ₗ
        (jimboOrderCongr R n e).symm.toLinearMap = jimboGenerator q j k := by
  refine LinearMap.ext fun v ↦ ?_
  calc
    ((jimboOrderCongr R n e).toLinearMap ∘ₗ jimboGenerator q j k ∘ₗ
        (jimboOrderCongr R n e).symm.toLinearMap) v
      = jimboOrderCongr R n e (jimboGenerator q j k ((jimboOrderCongr R n e).symm v)) := rfl
    _ = jimboGenerator q j k (jimboOrderCongr R n e ((jimboOrderCongr R n e).symm v)) :=
        jimboOrderCongr_jimboGenerator e q j k _
    _ = jimboGenerator q j k v := by rw [LinearEquiv.apply_symm_apply]

/-- Conjugating `TypeAHeckeAlgebra.jimbo ι q x` by `jimboOrderCongr R n e` yields
`TypeAHeckeAlgebra.jimbo κ q x`. -/
theorem jimboOrderCongr_conj_heckeJimbo (e : ι ≃o κ) (q : Rˣ) (x : TypeAHeckeAlgebra R q n) :
    (jimboOrderCongr R n e).toLinearMap ∘ₗ TypeAHeckeAlgebra.jimbo ι q x ∘ₗ
        (jimboOrderCongr R n e).symm.toLinearMap = TypeAHeckeAlgebra.jimbo κ q x := by
  let conjHom : TypeAHeckeAlgebra R q n →ₐ[R] Module.End R ((Fin n → κ) →₀ R) :=
    (LinearEquiv.conjAlgEquiv R (jimboOrderCongr R n e)).toAlgHom.comp
      (TypeAHeckeAlgebra.jimbo ι q)
  have hhom : conjHom = TypeAHeckeAlgebra.jimbo κ q :=
    TypeAHeckeAlgebra.hom_ext fun i ↦ by
      simpa [conjHom, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_assoc] using
        jimboOrderCongr_conj_jimboGenerator e q (BraidGroup.strand i) (BraidGroup.strandSucc i)
  simpa [conjHom, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_assoc] using
    DFunLike.congr_fun hhom x

/-- `jimboOrderCongr` intertwines `TypeAHeckeAlgebra.jimbo`. -/
theorem jimboOrderCongr_heckeJimbo (e : ι ≃o κ) (q : Rˣ) (x : TypeAHeckeAlgebra R q n)
    (v : (Fin n → ι) →₀ R) :
    jimboOrderCongr R n e (TypeAHeckeAlgebra.jimbo ι q x v) =
      TypeAHeckeAlgebra.jimbo κ q x (jimboOrderCongr R n e v) := by
  have h := DFunLike.congr_fun (jimboOrderCongr_conj_heckeJimbo e q x) (jimboOrderCongr R n e v)
  change jimboOrderCongr R n e
      (TypeAHeckeAlgebra.jimbo ι q x ((jimboOrderCongr R n e).symm (jimboOrderCongr R n e v))) =
    TypeAHeckeAlgebra.jimbo κ q x (jimboOrderCongr R n e v) at h
  rwa [LinearEquiv.symm_apply_apply] at h

/-- Conjugating `jimbo ι q b` by `jimboOrderCongr R n e` yields `jimbo κ q b`. -/
theorem jimboOrderCongr_conj_jimbo (e : ι ≃o κ) (q : Rˣ) (b : BraidGroup n) :
    (jimboOrderCongr R n e).toLinearMap ∘ₗ
        (jimbo ι q b : Module.End R ((Fin n → ι) →₀ R)) ∘ₗ
        (jimboOrderCongr R n e).symm.toLinearMap =
      (jimbo κ q b : Module.End R ((Fin n → κ) →₀ R)) := by
  rw [← TypeAHeckeAlgebra.jimbo_braidHom, ← TypeAHeckeAlgebra.jimbo_braidHom]
  exact jimboOrderCongr_conj_heckeJimbo e q
    (TypeAHeckeAlgebra.braidHom R q n b : TypeAHeckeAlgebra R q n)

/-- `jimboOrderCongr` intertwines the Jimbo braid representation `jimbo`. -/
theorem jimboOrderCongr_jimbo (e : ι ≃o κ) (q : Rˣ) (b : BraidGroup n) (v : (Fin n → ι) →₀ R) :
    jimboOrderCongr R n e ((jimbo ι q b : Module.End R ((Fin n → ι) →₀ R)) v) =
      (jimbo κ q b : Module.End R ((Fin n → κ) →₀ R)) (jimboOrderCongr R n e v) := by
  rw [← TypeAHeckeAlgebra.jimbo_braidHom, ← TypeAHeckeAlgebra.jimbo_braidHom]
  exact jimboOrderCongr_heckeJimbo e q
    (TypeAHeckeAlgebra.braidHom R q n b : TypeAHeckeAlgebra R q n) v
end OrderCongrIntertwine

section BaseChangeSemiring
variable {R S : Type*} [Semiring R] [Semiring S]

private theorem units_map_eq_of_map_val (φ : R →+* S) {q : Rˣ} {q' : Sˣ}
    (hq : φ (q : R) = (q' : S)) : Units.map φ.toMonoidHom q = q' := by
  apply Units.ext
  have hmul : (q' : S) * φ ((q⁻¹ : Rˣ) : R) = 1 := by rw [← hq, ← map_mul, Units.mul_inv, map_one]
  have _hinv : ((q'⁻¹ : Sˣ) : S) = φ ((q⁻¹ : Rˣ) : R) := Units.inv_eq_of_mul_eq_one_right hmul
  exact hq

/-- Scalar base change for `jimboWeight` along `φ : R →+* S` via `Units.map φ.toMonoidHom`. -/
@[simp] theorem map_jimboWeight_unitsMap {N : ℕ} (φ : R →+* S) (q : Rˣ) (a : Fin N) :
    φ (jimboWeight q a) = jimboWeight (Units.map φ.toMonoidHom q) a := by
  rw [jimboWeight_def, jimboWeight_def, ← map_zpow (Units.map φ.toMonoidHom) q]; rfl

/-- Scalar base change for `jimboWeight` along `φ : R →+* S` when `φ q = q'`. -/
theorem map_jimboWeight {N : ℕ} (φ : R →+* S) {q : Rˣ} {q' : Sˣ} (hq : φ (q : R) = (q' : S))
    (a : Fin N) : φ (jimboWeight q a) = jimboWeight q' a := by
  rw [← units_map_eq_of_map_val φ hq, map_jimboWeight_unitsMap]
end BaseChangeSemiring

section BaseChangeCommSemiring
variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Scalar base change for `jimboEnhancement` along `φ : R →+* S` via `Units.map φ.toMonoidHom`. -/
@[simp] theorem mapRange_jimboEnhancement_unitsMap {N n : ℕ} (φ : R →+* S) {hf : φ 0 = 0} (q : Rˣ)
    (v : (Fin n → Fin N) →₀ R) :
    Finsupp.mapRange φ hf (jimboEnhancement q v) =
      jimboEnhancement (Units.map φ.toMonoidHom q) (Finsupp.mapRange φ hf v) := by
  ext w; simp [Finsupp.mapRange_apply, jimboEnhancement_apply, map_mul, map_prod]

/-- Scalar base change for `jimboEnhancement` along `φ : R →+* S` when `φ q = q'`. -/
theorem mapRange_jimboEnhancement {N n : ℕ} (φ : R →+* S) {hf : φ 0 = 0} {q : Rˣ} {q' : Sˣ}
    (hq : φ (q : R) = (q' : S)) (v : (Fin n → Fin N) →₀ R) :
    Finsupp.mapRange φ hf (jimboEnhancement q v) =
      jimboEnhancement q' (Finsupp.mapRange φ hf v) := by
  rw [← units_map_eq_of_map_val φ hq, mapRange_jimboEnhancement_unitsMap]
end BaseChangeCommSemiring

section BaseChangeCommRing
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Scalar base change for `jimboGenerator` along `φ : R →+* S` via `Units.map φ.toMonoidHom`. -/
@[simp] theorem mapRange_jimboGenerator_unitsMap {ι : Type*} [LinearOrder ι] {n : ℕ} (φ : R →+* S)
    {hf : φ 0 = 0} (q : Rˣ) (j k : Fin n) (v : (Fin n → ι) →₀ R) :
    Finsupp.mapRange φ hf (jimboGenerator q j k v) =
      jimboGenerator (Units.map φ.toMonoidHom q) j k (Finsupp.mapRange φ hf v) := by
  have hinv : φ ((q⁻¹ : Rˣ) : R) = (((Units.map φ.toMonoidHom q)⁻¹ : Sˣ) : S) := by
    rw [← map_inv (Units.map φ.toMonoidHom) q]; rfl
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp [Finsupp.mapRange_add, map_add, h₁, h₂]
  | single w c =>
    have hsmul (r : R) (x : (Fin n → ι) →₀ R) :
        Finsupp.mapRange φ hf (r • x) = φ r • Finsupp.mapRange φ hf x := by
      ext u; simp [Finsupp.mapRange_apply]
    have hadd (x y : (Fin n → ι) →₀ R) :
        Finsupp.mapRange φ hf (x + y) =
          Finsupp.mapRange φ hf x + Finsupp.mapRange φ hf y := by
      ext u; simp [Finsupp.mapRange_apply]
    rw [← smul_single_one, map_smul, hsmul, hsmul, map_smul, Finsupp.mapRange_single, map_one,
      jimboGenerator_single_one, jimboGenerator_single_one]
    congr 1
    split_ifs
    · rw [hsmul, Finsupp.mapRange_single, map_one]; rfl
    · rw [Finsupp.mapRange_single, map_one]
    · rw [hadd, Finsupp.mapRange_single, hsmul, Finsupp.mapRange_single, map_one, map_sub, hinv]
      rfl

/-- Scalar base change for `jimboGenerator` along `φ : R →+* S` when `φ q = q'`. -/
theorem mapRange_jimboGenerator {ι : Type*} [LinearOrder ι] {n : ℕ} (φ : R →+* S) {hf : φ 0 = 0}
    {q : Rˣ} {q' : Sˣ} (hq : φ (q : R) = (q' : S)) (j k : Fin n) (v : (Fin n → ι) →₀ R) :
    Finsupp.mapRange φ hf (jimboGenerator q j k v) =
      jimboGenerator q' j k (Finsupp.mapRange φ hf v) := by
  rw [← units_map_eq_of_map_val φ hq, mapRange_jimboGenerator_unitsMap]

/-- Scalar base change for `jimbo` along `φ : R →+* S` via `Units.map φ.toMonoidHom`. -/
@[simp]
theorem mapRange_jimbo_unitsMap {ι : Type*} [LinearOrder ι] {n : ℕ} (φ : R →+* S) {hf : φ 0 = 0}
    (q : Rˣ) (b : BraidGroup n) (v : (Fin n → ι) →₀ R) :
    Finsupp.mapRange φ hf ((jimbo ι q b : Module.End R ((Fin n → ι) →₀ R)) v) =
      (jimbo ι (Units.map φ.toMonoidHom q) b : Module.End S ((Fin n → ι) →₀ S))
        (Finsupp.mapRange φ hf v) := by
  induction b using BraidGroup.sigma_induction_on generalizing v with
  | sigma i => simp [jimbo_sigma, jimboUnit_val]
  | one => simp
  | mul b c hb hc => simp [mul_apply_eq_comp, hc, hb]
  | inv b hb =>
    let q' : Sˣ := Units.map φ.toMonoidHom q
    have h := congrArg
      (fun x ↦ (((jimbo ι q' b)⁻¹ : (Module.End S ((Fin n → ι) →₀ S))ˣ) :
        Module.End S ((Fin n → ι) →₀ S)) x)
      (hb ((((jimbo ι q b)⁻¹ : (Module.End R ((Fin n → ι) →₀ R))ˣ) :
        Module.End R ((Fin n → ι) →₀ R)) v))
    simpa only [q', map_inv, ← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, mul_inv_cancel,
      Units.val_one, one_apply_eq_self] using h.symm

/-- Scalar base change for `jimbo` along `φ : R →+* S` when `φ q = q'`. -/
theorem mapRange_jimbo {ι : Type*} [LinearOrder ι] {n : ℕ} (φ : R →+* S) {hf : φ 0 = 0}
    {q : Rˣ} {q' : Sˣ} (hq : φ (q : R) = (q' : S)) (b : BraidGroup n) (v : (Fin n → ι) →₀ R) :
    Finsupp.mapRange φ hf ((jimbo ι q b : Module.End R ((Fin n → ι) →₀ R)) v) =
      (jimbo ι q' b : Module.End S ((Fin n → ι) →₀ S)) (Finsupp.mapRange φ hf v) := by
  rw [← units_map_eq_of_map_val φ hq, mapRange_jimbo_unitsMap]

/-- Matrix-entry base change for `jimbo` along `φ : R →+* S` via `Units.map φ.toMonoidHom`. -/
@[simp] theorem map_jimbo_single_apply_unitsMap {ι : Type*} [LinearOrder ι] {n : ℕ} (φ : R →+* S)
    (q : Rˣ) (b : BraidGroup n) (w u : Fin n → ι) :
    φ (((jimbo ι q b : Module.End R ((Fin n → ι) →₀ R)) (Finsupp.single w 1)) u) =
      ((jimbo ι (Units.map φ.toMonoidHom q) b : Module.End S ((Fin n → ι) →₀ S))
        (Finsupp.single w 1)) u := by
  have h := congrArg (fun z : (Fin n → ι) →₀ S ↦ z u)
    (mapRange_jimbo_unitsMap φ (hf := map_zero φ) q b (Finsupp.single w 1))
  rwa [Finsupp.mapRange_apply, Finsupp.mapRange_single, map_one] at h

/-- Matrix-entry form of scalar base change for `jimbo` along `φ : R →+* S` when `φ q = q'`. -/
theorem map_jimbo_single_apply {ι : Type*} [LinearOrder ι] {n : ℕ} (φ : R →+* S) {q : Rˣ}
    {q' : Sˣ} (hq : φ (q : R) = (q' : S)) (b : BraidGroup n) (w u : Fin n → ι) :
    φ (((jimbo ι q b : Module.End R ((Fin n → ι) →₀ R)) (Finsupp.single w 1)) u) =
      ((jimbo ι q' b : Module.End S ((Fin n → ι) →₀ S)) (Finsupp.single w 1)) u := by
  rw [← units_map_eq_of_map_val φ hq, map_jimbo_single_apply_unitsMap]

/-- Scalar base change for `jimboWeightedTrace` along `φ : R →+* S` via `Units.map`. -/
@[simp]
theorem map_jimboWeightedTrace_unitsMap {N n : ℕ} (φ : R →+* S) (q : Rˣ) (b : BraidGroup n) :
    φ (jimboWeightedTrace (N := N) q b) =
      jimboWeightedTrace (N := N) (Units.map φ.toMonoidHom q) b := by
  rw [jimboWeightedTrace_eq_sum, jimboWeightedTrace_eq_sum]; simp [map_sum, map_mul, map_prod]

/-- Scalar base change for `jimboWeightedTrace` along `φ : R →+* S` when `φ q = q'`. -/
theorem map_jimboWeightedTrace {N n : ℕ} (φ : R →+* S) {q : Rˣ} {q' : Sˣ}
    (hq : φ (q : R) = (q' : S)) (b : BraidGroup n) :
    φ (jimboWeightedTrace (N := N) q b) = jimboWeightedTrace (N := N) q' b := by
  rw [← units_map_eq_of_map_val φ hq, map_jimboWeightedTrace_unitsMap]
end BaseChangeCommRing

/-! ### Spectral annihilation and `q`-symmetric / `q`-antisymmetric idempotents -/

section SpectralIdempotents
variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] {n : ℕ}

/-- Quadratic spectral annihilation `(R_{j,k}(q) - q • 1) * (R_{j,k}(q) + q⁻¹ • 1) = 0` for all
strand indices `j, k : Fin n` (by the Hecke relation when `j ≠ k` and `jimboGenerator_self` when
`j = k`). -/
theorem jimboGenerator_sub_mul_add_inv (q : Rˣ) (j k : Fin n) :
    (jimboGenerator (ι := ι) q j k - (q : R) • 1) *
      (jimboGenerator q j k + ((q⁻¹ : Rˣ) : R) • 1) = 0 := by
  rcases eq_or_ne j k with rfl | hjk
  · have h0 : ((q : R) • (1 : Module.End R ((Fin n → ι) →₀ R)) - (q : R) • 1) = 0 := by module
    rw [jimboGenerator_self, h0, zero_mul]
  · have hsub : jimboGenerator (ι := ι) q j k - (q : R) • 1 =
        jimboGenerator q j k + (-(q : R)) • 1 := by module
    rw [hsub, add_mul, mul_add, mul_add, jimboGenerator_mul_self q hjk]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, mul_neg, q.inv_mul]
    module

/-- Commuted quadratic spectral annihilation `(R_{j,k}(q) + q⁻¹ • 1) * (R_{j,k}(q) - q • 1) = 0`
for all strand indices `j, k : Fin n`. -/
theorem jimboGenerator_add_inv_mul_sub (q : Rˣ) (j k : Fin n) :
    (jimboGenerator (ι := ι) q j k + ((q⁻¹ : Rˣ) : R) • 1) *
      (jimboGenerator q j k - (q : R) • 1) = 0 := by
  rcases eq_or_ne j k with rfl | hjk
  · have h0 : ((q : R) • (1 : Module.End R ((Fin n → ι) →₀ R)) - (q : R) • 1) = 0 := by module
    rw [jimboGenerator_self, h0, mul_zero]
  · have hsub : jimboGenerator (ι := ι) q j k - (q : R) • 1 =
        jimboGenerator q j k + (-(q : R)) • 1 := by module
    rw [hsub, add_mul, mul_add, mul_add, jimboGenerator_mul_self q hjk]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, neg_mul, q.mul_inv]
    module

/-- A basis word `w` with `w j = w k` is a `q`-eigenvector of `jimboGenerator q j k`. -/
theorem jimboGenerator_single_of_eq (q : Rˣ) (j k : Fin n) {w : Fin n → ι} (hw : w j = w k)
    (c : R) : jimboGenerator q j k (Finsupp.single w c) = (q : R) • Finsupp.single w c := by
  rw [← smul_single_one, map_smul, jimboGenerator_single_one, ite_eq_left hw, smul_comm]

/-- For `w j < w k`, `single (w ∘ Equiv.swap j k) 1 + q⁻¹ • single w 1` is a `q`-eigenvector of
`jimboGenerator q j k`. -/
theorem jimboGenerator_symEigenvector (q : Rˣ) {j k : Fin n} {w : Fin n → ι} (hw : w j < w k) :
    jimboGenerator q j k
        (Finsupp.single (w ∘ Equiv.swap j k) 1 + ((q⁻¹ : Rˣ) : R) • Finsupp.single w 1) =
      (q : R) •
        (Finsupp.single (w ∘ Equiv.swap j k) 1 + ((q⁻¹ : Rˣ) : R) • Finsupp.single w 1) := by
  have heval : (jimboGenerator q j k + ((q⁻¹ : Rˣ) : R) • 1) (Finsupp.single w 1) =
      Finsupp.single (w ∘ Equiv.swap j k) 1 + ((q⁻¹ : Rˣ) : R) • Finsupp.single w 1 := by
    simp [jimboGenerator_single_one, hw.ne, hw]
  have hzero := congrArg (fun f : Module.End R ((Fin n → ι) →₀ R) ↦ f (Finsupp.single w 1))
    (jimboGenerator_sub_mul_add_inv (ι := ι) q j k)
  rw [mul_apply_eq_comp, heval, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    LinearMap.zero_apply] at hzero
  exact sub_eq_zero.1 hzero

/-- For `w j < w k`, `single (w ∘ Equiv.swap j k) 1 - q • single w 1` is a `(-q⁻¹)`-eigenvector of
`jimboGenerator q j k`. -/
theorem jimboGenerator_antisymEigenvector (q : Rˣ) {j k : Fin n} {w : Fin n → ι}
    (hw : w j < w k) :
    jimboGenerator q j k
        (Finsupp.single (w ∘ Equiv.swap j k) 1 - (q : R) • Finsupp.single w 1) =
      (-((q⁻¹ : Rˣ) : R)) •
        (Finsupp.single (w ∘ Equiv.swap j k) 1 - (q : R) • Finsupp.single w 1) := by
  have heval : (jimboGenerator q j k - (q : R) • 1) (Finsupp.single w 1) =
      Finsupp.single (w ∘ Equiv.swap j k) 1 - (q : R) • Finsupp.single w 1 := by
    simp [jimboGenerator_single_one, hw.ne, hw]
  have hzero := congrArg (fun f : Module.End R ((Fin n → ι) →₀ R) ↦ f (Finsupp.single w 1))
    (jimboGenerator_add_inv_mul_sub (ι := ι) q j k)
  rw [mul_apply_eq_comp, heval, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    LinearMap.zero_apply] at hzero
  rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hzero

/-- The `q`-symmetric spectral operator `u⁻¹ • (R_{j,k}(q) + q⁻¹ • 1)`. -/
noncomputable def jimboSymIdempotent (q u : Rˣ) (j k : Fin n) :
    Module.End R ((Fin n → ι) →₀ R) :=
  ((u⁻¹ : Rˣ) : R) • (jimboGenerator q j k + ((q⁻¹ : Rˣ) : R) • 1)

/-- Defining equation for `PaperLib.KnotTheory.jimboSymIdempotent`. -/
theorem jimboSymIdempotent_def (q u : Rˣ) (j k : Fin n) :
    jimboSymIdempotent (ι := ι) q u j k =
      ((u⁻¹ : Rˣ) : R) • (jimboGenerator q j k + ((q⁻¹ : Rˣ) : R) • 1) := (rfl)

/-- Action of `jimboSymIdempotent q u j k` on a vector `v`. -/
@[simp, grind =] theorem jimboSymIdempotent_apply (q u : Rˣ) (j k : Fin n) (v : (Fin n → ι) →₀ R) :
    jimboSymIdempotent q u j k v =
      ((u⁻¹ : Rˣ) : R) • (jimboGenerator q j k v + ((q⁻¹ : Rˣ) : R) • v) := by
  simp [jimboSymIdempotent_def]

/-- The `q`-antisymmetric spectral operator `-u⁻¹ • (R_{j,k}(q) - q • 1)`. -/
noncomputable def jimboAntisymIdempotent (q u : Rˣ) (j k : Fin n) :
    Module.End R ((Fin n → ι) →₀ R) :=
  -(((u⁻¹ : Rˣ) : R) • (jimboGenerator q j k - (q : R) • 1))

/-- Defining equation for `PaperLib.KnotTheory.jimboAntisymIdempotent`. -/
theorem jimboAntisymIdempotent_def (q u : Rˣ) (j k : Fin n) :
    jimboAntisymIdempotent (ι := ι) q u j k =
      -(((u⁻¹ : Rˣ) : R) • (jimboGenerator q j k - (q : R) • 1)) := (rfl)

/-- Action of `jimboAntisymIdempotent q u j k` on a vector `v`. -/
@[simp, grind =]
theorem jimboAntisymIdempotent_apply (q u : Rˣ) (j k : Fin n) (v : (Fin n → ι) →₀ R) :
    jimboAntisymIdempotent q u j k v =
      -(((u⁻¹ : Rˣ) : R) • (jimboGenerator q j k v - (q : R) • v)) := by
  simp [jimboAntisymIdempotent_def]

/-- Completeness `P⁺ + P⁻ = 1` when `(u : R) = q + q⁻¹`. -/
theorem jimboSymIdempotent_add_jimboAntisymIdempotent {q u : Rˣ}
    (hu : (u : R) = (q : R) + ((q⁻¹ : Rˣ) : R)) (j k : Fin n) :
    jimboSymIdempotent (ι := ι) q u j k + jimboAntisymIdempotent q u j k = 1 := by
  rw [jimboSymIdempotent_def, jimboAntisymIdempotent_def]
  calc
    ((u⁻¹ : Rˣ) : R) • (jimboGenerator (ι := ι) q j k + ((q⁻¹ : Rˣ) : R) • 1) +
        -(((u⁻¹ : Rˣ) : R) • (jimboGenerator q j k - (q : R) • 1))
      = ((u⁻¹ : Rˣ) : R) • ((q : R) + ((q⁻¹ : Rˣ) : R)) • 1 := by module
    _ = 1 := by rw [← hu, smul_smul, u.inv_mul, one_smul]

/-- Orthogonality `P_{j,k}^+(q, u) * P_{j,k}^-(q, u) = 0`. -/
theorem jimboSymIdempotent_mul_jimboAntisymIdempotent (q u : Rˣ) (j k : Fin n) :
    jimboSymIdempotent (ι := ι) q u j k * jimboAntisymIdempotent q u j k = 0 := by
  have hneg : -(((u⁻¹ : Rˣ) : R) • (jimboGenerator (ι := ι) q j k - (q : R) • 1)) =
      (-((u⁻¹ : Rˣ) : R)) • (jimboGenerator q j k - (q : R) • 1) := by module
  rw [jimboSymIdempotent_def, jimboAntisymIdempotent_def, hneg, smul_mul_assoc, mul_smul_comm,
    jimboGenerator_add_inv_mul_sub, smul_zero, smul_zero]

/-- Orthogonality `P_{j,k}^-(q, u) * P_{j,k}^+(q, u) = 0`. -/
theorem jimboAntisymIdempotent_mul_jimboSymIdempotent (q u : Rˣ) (j k : Fin n) :
    jimboAntisymIdempotent (ι := ι) q u j k * jimboSymIdempotent q u j k = 0 := by
  have hneg : -(((u⁻¹ : Rˣ) : R) • (jimboGenerator (ι := ι) q j k - (q : R) • 1)) =
      (-((u⁻¹ : Rˣ) : R)) • (jimboGenerator q j k - (q : R) • 1) := by module
  rw [jimboAntisymIdempotent_def, jimboSymIdempotent_def, hneg, smul_mul_assoc, mul_smul_comm,
    jimboGenerator_sub_mul_add_inv, smul_zero, smul_zero]

/-- When `(u : R) = q + q⁻¹`, `jimboSymIdempotent q u j k` satisfies `P⁺ * P⁺ = P⁺`. -/
theorem jimboSymIdempotent_mul_self {q u : Rˣ}
    (hu : (u : R) = (q : R) + ((q⁻¹ : Rˣ) : R)) (j k : Fin n) :
    jimboSymIdempotent (ι := ι) q u j k * jimboSymIdempotent q u j k =
      jimboSymIdempotent q u j k := by
  calc
    jimboSymIdempotent (ι := ι) q u j k * jimboSymIdempotent q u j k
      = jimboSymIdempotent q u j k *
          (jimboSymIdempotent q u j k + jimboAntisymIdempotent q u j k) := by
          rw [mul_add, jimboSymIdempotent_mul_jimboAntisymIdempotent, add_zero]
    _ = jimboSymIdempotent q u j k := by
          rw [jimboSymIdempotent_add_jimboAntisymIdempotent hu, mul_one]

/-- When `(u : R) = q + q⁻¹`, `jimboSymIdempotent q u j k` is an idempotent endomorphism. -/
theorem isIdempotentElem_jimboSymIdempotent {q u : Rˣ}
    (hu : (u : R) = (q : R) + ((q⁻¹ : Rˣ) : R)) (j k : Fin n) :
    IsIdempotentElem (jimboSymIdempotent (ι := ι) q u j k) :=
  jimboSymIdempotent_mul_self hu j k

/-- When `(u : R) = q + q⁻¹`, `jimboAntisymIdempotent q u j k` satisfies `P⁻ * P⁻ = P⁻`. -/
theorem jimboAntisymIdempotent_mul_self {q u : Rˣ}
    (hu : (u : R) = (q : R) + ((q⁻¹ : Rˣ) : R)) (j k : Fin n) :
    jimboAntisymIdempotent (ι := ι) q u j k * jimboAntisymIdempotent q u j k =
      jimboAntisymIdempotent q u j k := by
  calc
    jimboAntisymIdempotent (ι := ι) q u j k * jimboAntisymIdempotent q u j k
      = jimboAntisymIdempotent q u j k *
          (jimboSymIdempotent q u j k + jimboAntisymIdempotent q u j k) := by
          rw [mul_add, jimboAntisymIdempotent_mul_jimboSymIdempotent, zero_add]
    _ = jimboAntisymIdempotent q u j k := by
          rw [jimboSymIdempotent_add_jimboAntisymIdempotent hu, mul_one]

/-- When `(u : R) = q + q⁻¹`, `jimboAntisymIdempotent q u j k` is an idempotent endomorphism. -/
theorem isIdempotentElem_jimboAntisymIdempotent {q u : Rˣ}
    (hu : (u : R) = (q : R) + ((q⁻¹ : Rˣ) : R)) (j k : Fin n) :
    IsIdempotentElem (jimboAntisymIdempotent (ι := ι) q u j k) :=
  jimboAntisymIdempotent_mul_self hu j k

/-- Spectral decomposition `jimboGenerator q j k = q • P⁺ - q⁻¹ • P⁻` when `(u : R) = q + q⁻¹`. -/
theorem jimboGenerator_eq_sub_idempotents {q u : Rˣ}
    (hu : (u : R) = (q : R) + ((q⁻¹ : Rˣ) : R)) (j k : Fin n) :
    jimboGenerator (ι := ι) q j k =
      (q : R) • jimboSymIdempotent q u j k - ((q⁻¹ : Rˣ) : R) • jimboAntisymIdempotent q u j k := by
  rw [jimboSymIdempotent_def, jimboAntisymIdempotent_def]
  calc
    jimboGenerator (ι := ι) q j k
      = (((u⁻¹ : Rˣ) : R) * (u : R)) • jimboGenerator q j k := by rw [u.inv_mul, one_smul]
    _ = ((u⁻¹ : Rˣ) : R) • (((q : R) + ((q⁻¹ : Rˣ) : R)) • jimboGenerator q j k) := by
          rw [smul_smul, hu]
    _ = (q : R) • (((u⁻¹ : Rˣ) : R) • (jimboGenerator q j k + ((q⁻¹ : Rˣ) : R) • 1)) -
          ((q⁻¹ : Rˣ) : R) •
            (-(((u⁻¹ : Rˣ) : R) • (jimboGenerator q j k - (q : R) • 1))) := by module

/-- Spectral decomposition `jimboGenerator q j k + (q⁻¹ - q) • 1 = q⁻¹ • P⁺ - q • P⁻` when
`(u : R) = q + q⁻¹`. -/
theorem jimboGenerator_add_sub_eq_sub_idempotents {q u : Rˣ}
    (hu : (u : R) = (q : R) + ((q⁻¹ : Rˣ) : R)) (j k : Fin n) :
    jimboGenerator (ι := ι) q j k + (((q⁻¹ : Rˣ) : R) - q) • 1 =
      ((q⁻¹ : Rˣ) : R) • jimboSymIdempotent q u j k -
        (q : R) • jimboAntisymIdempotent q u j k := by
  rw [jimboSymIdempotent_def, jimboAntisymIdempotent_def]
  calc
    jimboGenerator (ι := ι) q j k + (((q⁻¹ : Rˣ) : R) - q) • 1
      = (((u⁻¹ : Rˣ) : R) * (u : R)) •
          (jimboGenerator q j k + (((q⁻¹ : Rˣ) : R) - q) • 1) := by rw [u.inv_mul, one_smul]
    _ = ((u⁻¹ : Rˣ) : R) • (((q : R) + ((q⁻¹ : Rˣ) : R)) •
          (jimboGenerator q j k + (((q⁻¹ : Rˣ) : R) - q) • 1)) := by rw [smul_smul, hu]
    _ = ((q⁻¹ : Rˣ) : R) • (((u⁻¹ : Rˣ) : R) • (jimboGenerator q j k + ((q⁻¹ : Rˣ) : R) • 1)) -
          (q : R) • (-(((u⁻¹ : Rˣ) : R) • (jimboGenerator q j k - (q : R) • 1))) := by module

/-- Spectral decomposition of `(jimboUnit q i)⁻¹` into `jimboSymIdempotent` and
`jimboAntisymIdempotent` when `(u : R) = q + q⁻¹`. -/
theorem jimboUnit_inv_val_eq_sub_idempotents {q u : Rˣ}
    (hu : (u : R) = (q : R) + ((q⁻¹ : Rˣ) : R)) (i : Fin (n - 1)) :
    (((jimboUnit (ι := ι) q i)⁻¹ : (Module.End R ((Fin n → ι) →₀ R))ˣ) :
      Module.End R ((Fin n → ι) →₀ R)) =
      ((q⁻¹ : Rˣ) : R) • jimboSymIdempotent q u (BraidGroup.strand i) (BraidGroup.strandSucc i) -
        (q : R) • jimboAntisymIdempotent q u (BraidGroup.strand i) (BraidGroup.strandSucc i) := by
  rw [jimboUnit_inv_val, jimboGenerator_add_sub_eq_sub_idempotents hu]

/-- Non-vacuity witness: over any nontrivial commutative ring `R`, whenever `(u : R) = q + q⁻¹`,
both `jimboSymIdempotent` and `jimboAntisymIdempotent` on `Fin 2 → Fin 2` are nonzero. -/
theorem jimboSymIdempotent_ne_zero_and_jimboAntisymIdempotent_ne_zero [Nontrivial R] {q u : Rˣ}
    (hu : (u : R) = (q : R) + ((q⁻¹ : Rˣ) : R)) :
    jimboSymIdempotent (ι := Fin 2) q u (0 : Fin 2) 1 ≠ 0 ∧
      jimboAntisymIdempotent (ι := Fin 2) q u (0 : Fin 2) 1 ≠ 0 := by
  constructor
  · intro hsym
    have heval := congrArg
      (fun f : Module.End R ((Fin 2 → Fin 2) →₀ R) ↦
        f (Finsupp.single (fun _ ↦ (0 : Fin 2)) 1) (fun _ ↦ (0 : Fin 2))) hsym
    simp only [jimboSymIdempotent_apply, jimboGenerator_single_one, ↓reduceIte, ← add_smul, ← hu,
      smul_smul, u.inv_mul, one_smul, Finsupp.single_eq_same, LinearMap.zero_apply,
      Finsupp.coe_zero, Pi.zero_apply] at heval
    exact one_ne_zero heval
  · intro hanti
    have heval := congrArg
      (fun f : Module.End R ((Fin 2 → Fin 2) →₀ R) ↦
        f (Finsupp.single (id : Fin 2 → Fin 2) 1) (id ∘ Equiv.swap (0 : Fin 2) 1)) hanti
    have hlt : (id : Fin 2 → Fin 2) 0 < (id : Fin 2 → Fin 2) 1 := by decide
    have hne : id ∘ Equiv.swap (0 : Fin 2) 1 ≠ (id : Fin 2 → Fin 2) := by
      intro h; have h0 := congrFun h 0; simp at h0
    simp only [jimboAntisymIdempotent_apply, jimboGenerator_single_one, hlt.ne, hlt, ↓reduceIte,
      Finsupp.neg_apply, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne, smul_eq_mul, LinearMap.zero_apply, Finsupp.coe_zero,
      Pi.zero_apply, neg_eq_zero] at heval
    rw [mul_zero, sub_zero, mul_one] at heval
    exact Units.ne_zero u⁻¹ heval
end SpectralIdempotents

/-! ### Weight invariance, monochromatic character, triviality criterion, and ranks `0, 1` -/

section WeightInvariance
variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] {n : ℕ}

/-- Every `jimboGenerator q j k` preserves each multiset weight space `jimboWeightSpace R n m`. -/
theorem jimboGenerator_mem_jimboWeightSpace (q : Rˣ) (j k : Fin n) {m : Multiset ι}
    {v : (Fin n → ι) →₀ R} (hv : v ∈ jimboWeightSpace R n m) :
    jimboGenerator q j k v ∈ jimboWeightSpace R n m := by
  rw [jimboWeightSpace_def, Finsupp.supported_eq_span_single] at hv
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun r x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) hv
  rintro _ ⟨w, hw, rfl⟩
  rw [Set.mem_ofPred_eq] at hw; rw [jimboGenerator_single_one]
  have hw' : wordWeight (w ∘ Equiv.swap j k) = m := by simp [hw]
  split_ifs
  · exact Submodule.smul_mem _ _ (single_mem_jimboWeightSpace.2 (Or.inr hw))
  · exact single_mem_jimboWeightSpace.2 (Or.inr hw')
  · exact Submodule.add_mem _ (single_mem_jimboWeightSpace.2 (Or.inr hw'))
      (Submodule.smul_mem _ _ (single_mem_jimboWeightSpace.2 (Or.inr hw)))

/-- `TypeAHeckeAlgebra.jimbo ι q x` preserves every weight space `jimboWeightSpace R n m`. -/
theorem heckeJimbo_mem_jimboWeightSpace (q : Rˣ) (x : TypeAHeckeAlgebra R q n) {m : Multiset ι}
    {v : (Fin n → ι) →₀ R} (hv : v ∈ jimboWeightSpace R n m) :
    TypeAHeckeAlgebra.jimbo ι q x v ∈ jimboWeightSpace R n m := by
  have htop : x ∈ Algebra.adjoin R (Set.range (TypeAHeckeAlgebra.T (n := n) q)) := by
    rw [TypeAHeckeAlgebra.adjoin_range_T]; trivial
  refine Algebra.adjoin_induction
    (p := fun y _ ↦ ∀ {w : (Fin n → ι) →₀ R}, w ∈ jimboWeightSpace R n m →
      TypeAHeckeAlgebra.jimbo ι q y w ∈ jimboWeightSpace R n m)
    ?_ ?_ ?_ ?_ htop hv
  · rintro _ ⟨i, rfl⟩ w hw
    rw [TypeAHeckeAlgebra.jimbo_T]; exact jimboGenerator_mem_jimboWeightSpace q _ _ hw
  · intro r w hw
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
    exact Submodule.smul_mem _ r hw
  · intro _ _ _ _ hy₁ hy₂ _ hw
    rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ (hy₁ hw) (hy₂ hw)
  · intro _ _ _ _ hy₁ hy₂ _ hw
    rw [map_mul, mul_apply_eq_comp]; exact hy₁ (hy₂ hw)

/-- The Jimbo braid action `jimbo ι q b` preserves every weight space `jimboWeightSpace R n m`. -/
theorem jimbo_mem_jimboWeightSpace (q : Rˣ) (b : BraidGroup n) {m : Multiset ι}
    {v : (Fin n → ι) →₀ R} (hv : v ∈ jimboWeightSpace R n m) :
    (jimbo ι q b : Module.End R ((Fin n → ι) →₀ R)) v ∈ jimboWeightSpace R n m := by
  rw [← TypeAHeckeAlgebra.jimbo_braidHom]
  exact heckeJimbo_mem_jimboWeightSpace q
    (TypeAHeckeAlgebra.braidHom R q n b : TypeAHeckeAlgebra R q n) hv

/-- The inverse braid action `(jimbo ι q b)⁻¹` preserves every `jimboWeightSpace R n m`. -/
theorem jimbo_inv_mem_jimboWeightSpace (q : Rˣ) (b : BraidGroup n) {m : Multiset ι}
    {v : (Fin n → ι) →₀ R} (hv : v ∈ jimboWeightSpace R n m) :
    (((jimbo ι q b)⁻¹ : (Module.End R ((Fin n → ι) →₀ R))ˣ) :
      Module.End R ((Fin n → ι) →₀ R)) v ∈ jimboWeightSpace R n m := by
  simpa only [map_inv] using jimbo_mem_jimboWeightSpace q b⁻¹ hv

/-- `jimbo ι q b v` lies in `jimboWeightSpace R n m` iff `v` lies in `jimboWeightSpace R n m`. -/
@[simp, grind =] theorem jimbo_mem_jimboWeightSpace_iff (q : Rˣ) (b : BraidGroup n) {m : Multiset ι}
    {v : (Fin n → ι) →₀ R} :
    (jimbo ι q b : Module.End R ((Fin n → ι) →₀ R)) v ∈ jimboWeightSpace R n m ↔
      v ∈ jimboWeightSpace R n m := by
  refine ⟨fun h ↦ ?_, jimbo_mem_jimboWeightSpace q b⟩
  simpa only [← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_apply_eq_self] using jimbo_inv_mem_jimboWeightSpace q b h
end WeightInvariance

section EnhancementOnWeightSpace
/-- On `jimboWeightSpace R n m`, `jimboEnhancement q` acts by `(m.map (jimboWeight q)).prod`. -/
theorem jimboEnhancement_eq_smul_of_mem_jimboWeightSpace {R : Type*} [CommSemiring R] {N n : ℕ}
    (q : Rˣ) {m : Multiset (Fin N)} {v : (Fin n → Fin N) →₀ R}
    (hv : v ∈ jimboWeightSpace R n m) :
    jimboEnhancement q v = (m.map (jimboWeight q)).prod • v := by
  ext w; rw [jimboEnhancement_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hwm : wordWeight w = m
  · rw [← hwm, prod_map_wordWeight]
  · simp [mem_jimboWeightSpace.1 hv w hwm]
end EnhancementOnWeightSpace

section MonochromaticAndTriviality
variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] {n : ℕ}

/-- Every braid `b` acts on `single (fun _ ↦ a) c` by the exponent-sum character `q ^ ε(b)`. -/
@[simp] theorem jimbo_single_const (q : Rˣ) (b : BraidGroup n) (a : ι) (c : R) :
    (jimbo ι q b : Module.End R ((Fin n → ι) →₀ R)) (Finsupp.single (fun _ ↦ a) c) =
      (↑(q ^ Multiplicative.toAdd (ArtinGroup.exponentSum _ b)) : R) •
        Finsupp.single (fun _ ↦ a) c := by
  rw [← smul_single_one, map_smul, smul_comm]; congr 1
  induction b using BraidGroup.sigma_induction_on with
  | sigma i => simp [jimbo_sigma, jimboUnit_val, jimboGenerator_single_one]
  | one => simp
  | mul b b' hb hb' =>
    rw [map_mul, Units.val_mul, mul_apply_eq_comp, hb', LinearMap.map_smul, hb, smul_smul,
      map_mul, toAdd_mul, zpow_add, Units.val_mul, mul_comm]
  | inv b hb =>
    set e := Multiplicative.toAdd (ArtinGroup.exponentSum _ b)
    have h := congrArg
      (fun x ↦ (((jimbo ι q b)⁻¹ : (Module.End R ((Fin n → ι) →₀ R))ˣ) :
        Module.End R ((Fin n → ι) →₀ R)) x) hb
    rw [← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_apply_eq_self, LinearMap.map_smul] at h
    rw [map_inv, map_inv, toAdd_inv, zpow_neg]
    calc
      (((jimbo ι q b)⁻¹ : (Module.End R ((Fin n → ι) →₀ R))ˣ) :
          Module.End R ((Fin n → ι) →₀ R)) (Finsupp.single (fun _ ↦ a) 1)
        = (↑((q ^ e)⁻¹ * (q ^ e)) : R) •
            (((jimbo ι q b)⁻¹ : (Module.End R ((Fin n → ι) →₀ R))ˣ) :
              Module.End R ((Fin n → ι) →₀ R)) (Finsupp.single (fun _ ↦ a) 1) := by
          rw [inv_mul_cancel, Units.val_one, one_smul]
      _ = (↑((q ^ e)⁻¹) : R) • (↑(q ^ e) : R) •
            (((jimbo ι q b)⁻¹ : (Module.End R ((Fin n → ι) →₀ R))ˣ) :
              Module.End R ((Fin n → ι) →₀ R)) (Finsupp.single (fun _ ↦ a) 1) := by
          rw [Units.val_mul, mul_smul]
      _ = (↑((q ^ e)⁻¹) : R) • Finsupp.single (fun _ ↦ a) 1 := by rw [← h]

/-- Over a nontrivial ring and nonempty colour alphabet, `(jimbo ι q (sigma i) : End) = 1` iff
`q = 1` and all colours in `ι` are equal. -/
theorem val_jimbo_sigma_eq_one_iff [Nontrivial R] [Nonempty ι] (q : Rˣ) (i : Fin (n - 1)) :
    (jimbo ι q (BraidGroup.sigma i) : Module.End R ((Fin n → ι) →₀ R)) = 1 ↔
      q = 1 ∧ ∀ x y : ι, x = y := by
  classical
  constructor
  · intro h
    have hq : q = 1 := by
      obtain ⟨a⟩ := ‹Nonempty ι›
      have ha := congrArg
        (fun f : Module.End R ((Fin n → ι) →₀ R) ↦
          f (Finsupp.single (fun _ ↦ a) 1) (fun _ ↦ a)) h
      simp only [jimbo_single_const, BraidGroup.exponentSum_sigma, toAdd_ofAdd, zpow_one,
        Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, one_apply_eq_self] at ha
      exact Units.ext ha
    refine ⟨hq, fun x y ↦ ?_⟩
    by_contra hxy
    have hwlog : ∀ u v : ι, u < v → False := by
      intro u v huv
      set j := BraidGroup.strand i; set k := BraidGroup.strandSucc i
      have hjk : j ≠ k := BraidGroup.strand_ne_strandSucc i
      let w : Fin n → ι := Function.update (fun _ ↦ u) k v
      have hwj : w j = u := Function.update_of_ne hjk v (fun _ ↦ u)
      have hwk : w k = v := Function.update_self k v (fun _ ↦ u)
      have hwlt : w j < w k := by rw [hwj, hwk]; exact huv
      have hswap_ne : w ≠ w ∘ Equiv.swap j k := by
        intro hsw; have hswj := congrFun hsw j
        simp only [Function.comp_apply, Equiv.swap_apply_left, hwk, hwj] at hswj
        exact huv.ne hswj
      have heval := congrArg
        (fun f : Module.End R ((Fin n → ι) →₀ R) ↦ f (Finsupp.single w 1) w) h
      rw [jimbo_sigma, jimboUnit_val] at heval
      change jimboGenerator q j k (Finsupp.single w 1) w =
        (1 : Module.End R ((Fin n → ι) →₀ R)) (Finsupp.single w 1) w at heval
      rw [jimboGenerator_single_one, ite_eq_right hwlt.ne, ite_eq_left hwlt,
        Finsupp.single_eq_of_ne hswap_ne, one_apply_eq_self, Finsupp.single_eq_same] at heval
      exact zero_ne_one heval
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hwlog x y hlt
    · exact hwlog y x hgt
  · rintro ⟨rfl, hsub⟩; ext w : 2
    simp only [jimbo_sigma, jimboUnit_val, LinearMap.comp_apply, lsingle_apply,
      jimboGenerator_one_apply_single, one_apply_eq_self]
    rw [show w ∘ Equiv.swap (BraidGroup.strand i) (BraidGroup.strandSucc i) = w from
      funext fun _ ↦ hsub _ _]

/-- Over a nontrivial ring and nonempty colour alphabet, `jimbo ι q (BraidGroup.sigma i) = 1` iff
`q = 1` and all colours in `ι` are equal. -/
theorem jimbo_sigma_eq_one_iff [Nontrivial R] [Nonempty ι] (q : Rˣ) (i : Fin (n - 1)) :
    jimbo ι q (BraidGroup.sigma i) = 1 ↔ q = 1 ∧ ∀ x y : ι, x = y := by
  rw [Units.ext_iff, Units.val_one, val_jimbo_sigma_eq_one_iff]
end MonochromaticAndTriviality

section RankZeroAndOne
variable {R : Type*} [CommRing R] {n : ℕ}

/-- With `0` colours and `0` strands, the unique empty word gives weighted braid trace `1`. -/
@[simp] theorem jimboWeightedTrace_zero_colors_zero (q : Rˣ) (b : BraidGroup 0) :
    jimboWeightedTrace (N := 0) q b = 1 := by
  rw [BraidGroup.eq_one_of_le_one (Nat.zero_le 1) b, jimboWeightedTrace_one, pow_zero]

/-- With `0` colours and `n + 1` strands, the word set is empty and the weighted trace is `0`. -/
@[simp] theorem jimboWeightedTrace_zero_colors_succ (q : Rˣ) (b : BraidGroup (n + 1)) :
    jimboWeightedTrace (N := 0) q b = 0 := by
  have : IsEmpty (Fin (n + 1) → Fin 0) := ⟨fun w ↦ Fin.elim0 (w 0)⟩
  rw [jimboWeightedTrace_eq_sum]; simp

/-- With `0` colours on `n` strands, `jimboWeightedTrace` is `1` if `n = 0` and `0` otherwise. -/
theorem jimboWeightedTrace_zero_colors (q : Rˣ) (b : BraidGroup n) :
    jimboWeightedTrace (N := 0) q b = if n = 0 then 1 else 0 := by cases n <;> simp

/-- With `1` colour, `jimboWeightedTrace` is the writhe character `q ^ ε(b)`. -/
@[simp] theorem jimboWeightedTrace_one_color (q : Rˣ) (b : BraidGroup n) :
    jimboWeightedTrace (N := 1) q b =
      ↑(q ^ Multiplicative.toAdd (ArtinGroup.exponentSum _ b)) := by
  classical
  have huniv : (Finset.univ : Finset (Fin n → Fin 1)) = {fun _ ↦ 0} := by
    ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact funext fun i ↦ Subsingleton.elim (w i) 0
  have hw0 : jimboWeight q (0 : Fin 1) = 1 := by simp [jimboWeight_def]
  rw [jimboWeightedTrace_eq_sum, huniv, Finset.sum_singleton]; simp [jimbo_single_const, hw0]
end RankZeroAndOne
end PaperLib.KnotTheory

namespace PaperLib.MarkovBraid

open TauCeti TauCeti.MarkovBraid TauCeti.KnotTheory PaperLib.KnotTheory

section BaseChange
variable {R S : Type*} [CommRing R] [CommRing S]
/-- Scalar base change for `MarkovBraid.jimboTrace` along `φ : R →+* S` via `Units.map`. -/
@[simp] theorem map_jimboTrace_unitsMap {N : ℕ} (φ : R →+* S) (β : MarkovBraid) (q : Rˣ) :
    φ (β.jimboTrace (N := N) q) = β.jimboTrace (N := N) (Units.map φ.toMonoidHom q) := by
  rw [jimboTrace_def, jimboTrace_def, map_mul, map_jimboWeightedTrace_unitsMap]; congr 1
  rw [← map_pow (Units.map φ.toMonoidHom) q, ← map_zpow (Units.map φ.toMonoidHom)]; rfl

/-- Scalar base change for `MarkovBraid.jimboTrace` along `φ : R →+* S` when `φ q = q'`. -/
theorem map_jimboTrace {N : ℕ} (φ : R →+* S) (β : MarkovBraid) {q : Rˣ} {q' : Sˣ}
    (hq : φ (q : R) = (q' : S)) :
    φ (β.jimboTrace (N := N) q) = β.jimboTrace (N := N) q' := by
  have hu : Units.map φ.toMonoidHom q = q' := Units.ext hq
  rw [← hu, map_jimboTrace_unitsMap]
end BaseChange

section RankZeroAndOne
/-- With `0` colours, every Markov braid has writhe-normalized Jimbo trace `0`. -/
@[simp] theorem jimboTrace_zero_colors {R : Type*} [CommRing R] (β : MarkovBraid) (q : Rˣ) :
    β.jimboTrace (N := 0) q = 0 := by
  rw [jimboTrace_def, jimboWeightedTrace_zero_colors_succ, mul_zero]

/-- Over any field, with `0` colours, every Markov braid has reduced Jimbo trace `0`. -/
@[simp] theorem jimboReducedTrace_zero_colors {K : Type*} [Field K] (β : MarkovBraid) (q : Kˣ) :
    β.jimboReducedTrace (N := 0) q = 0 := by
  rw [jimboReducedTrace_def, jimboTrace_zero_colors, zero_div]

/-- With `1` colour, every Markov braid has writhe-normalized Jimbo trace `1`. -/
@[simp] theorem jimboTrace_one_color {R : Type*} [CommRing R] (β : MarkovBraid) (q : Rˣ) :
    β.jimboTrace (N := 1) q = 1 := by
  rw [jimboTrace_def, jimboWeightedTrace_one_color, pow_one, ← Units.val_mul, ← zpow_add,
    neg_add_cancel, zpow_zero, Units.val_one]

/-- Over any field, with `1` colour, every Markov braid has reduced Jimbo trace `1`. -/
@[simp] theorem jimboReducedTrace_one_color {K : Type*} [Field K] (β : MarkovBraid) (q : Kˣ) :
    β.jimboReducedTrace (N := 1) q = 1 := by
  rw [jimboReducedTrace_def, jimboTrace_one_color, Fin.sum_univ_one]
  have hw0 : jimboWeight q (0 : Fin 1) = 1 := by simp [jimboWeight_def]
  rw [hw0, div_one]
end RankZeroAndOne
end PaperLib.MarkovBraid
