module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Semisimple Matrix Representation Lifts, Character Rigidity, and Irreducible Two-Dimensional Models

This module develops a self-contained algebraic theory of semisimple matrix representation lifts
from traces and determinants, Artin-Dedekind linear independence of multiplicative characters,
Brauer-Nesbitt trace rigidity for split diagonal representations in characteristic zero,
Burnside-Schur scalar commutant criteria for irreducible `2 × 2` matrix representations, concrete
non-abelian dihedral and general linear models, and sharpness counterexamples demonstrating the
necessity of both semisimplification and characteristic zero.

The constructions and uniqueness principles formalized here underpin the passage from trace and
characteristic-polynomial compatibility to conjugacy of semisimple Galois representations, as in
R. Taylor (1991), Galois representations associated to Siegel modular forms of low weight, Duke
Math. J. 63, 281--332, Theorem 1, L. Nyssen (1996), Pseudo-representations, Math. Ann. 306,
257--283, R. Rouquier (1996), Caracterisation des caracteres et pseudo-caracteres, J. Algebra 180,
571--586, and G. Chenevier and M. Harris (2013), Construction of automorphic Galois
representations, II, Cambridge J. Math. 1, 53--73, Section 1.

## Main declarations

- `monoidHom_sum_eq_zero_of_injective_fin`, `distinct_monoidHom_linearIndependent`,
  `multiset_chars_eq_of_sum_trace_eq`, `exists_perm_chars_eq_of_sum_trace_eq`:
  Artin-Dedekind character independence and characteristic-zero multiset uniqueness.
- `IsGLConjugate`, `det_rep_eq_of_trace_eq_fin_two`, `permMat`, `permGLUnit`:
  `GL_n(K)`-conjugacy invariants, `2 × 2` determinant recovery, and permutation units.
- `SplitSemisimpleLift`, `SplitSemisimpleLift.toGLRep`,
  `SplitSemisimpleLift.conjugate_iff_trace_eq`, `trivialSplitLift`, `cyclotomicPairLift`:
  split semisimple lifts and trace-conjugacy rigidity.
- `IrreducibleTwoRep`, `IrreducibleTwoRep.exists_mul_ne_mul`,
  `IrreducibleTwoRep.intertwiner_eq_smul_of_conj`, `dihedralFourIrred`, `fullGLTwoIrred`:
  scalar-commutant irreducible `2 × 2` representations, Schur uniqueness, and concrete producers.
- `unipotent_shear_same_trace_not_conjugate`, `char_p_sum_trace_collision`,
  `dihedralFourGL_char_two_nonscalar_commutant`: sharpness counterexamples.
-/

@[expose] public section

namespace GaloisRepresentations.SemisimpleMatrixLift

/-! ### 1. Artin-Dedekind Linear Independence and Multiset Rigidity -/

section ArtinDedekind

section BasicCharMaps

variable {G K : Type*} [MulOneClass G] [CommRing K]

private def unitCharToMonoidHom (χ : G →* Kˣ) : G →* K := (Units.coeHom K).comp χ

private lemma unitCharToMonoidHom_injective :
    Function.Injective (unitCharToMonoidHom (G := G) (K := K)) := by
  intro χ₁ χ₂ h
  ext g
  exact DFunLike.congr_fun h g

/-- Characters `χ₁ χ₂ : G →* Kˣ` with equal coerced values in `K` at every `g : G` coincide. -/
theorem char_eq_of_forall_coe_eq {χ₁ χ₂ : G →* Kˣ}
    (h : ∀ g : G, (χ₁ g : K) = (χ₂ g : K)) : χ₁ = χ₂ := by
  ext g
  exact h g

end BasicCharMaps

variable {G K : Type*} [MulOneClass G] [CommRing K] [IsDomain K]

/-- Artin-Dedekind elimination for injective tuples of multiplicative maps `G →* K` into an
integral domain, proved from scratch by induction on `n` via translation `g ↦ g₀ * g`. -/
theorem monoidHom_sum_eq_zero_of_injective_fin :
    ∀ {n : ℕ} {φ : Fin n → (G →* K)}, Function.Injective φ →
      ∀ (c : Fin n → K), (∀ g : G, ∑ i : Fin n, c i * φ i g = 0) → ∀ i : Fin n, c i = 0
  | 0, _, _, _, _, i => Fin.elim0 i
  | n + 1, φ, hφ, c, hsum, i => by
    have hcast : ∀ j : Fin n, c j.castSucc = 0 := by
      intro j₀
      have hex : ∃ g₀ : G, φ j₀.castSucc g₀ ≠ φ (Fin.last n) g₀ := by
        by_contra h_all
        push Not at h_all
        exact Fin.castSucc_ne_last j₀ (hφ (MonoidHom.ext h_all))
      rcases hex with ⟨g₀, hg₀⟩
      have hsub : ∀ g : G, ∑ j : Fin n,
          (c j.castSucc * (φ j.castSucc g₀ - φ (Fin.last n) g₀)) * φ j.castSucc g = 0 := by
        intro g
        have hdiff : (∑ k : Fin (n + 1), c k * φ k (g₀ * g)) -
            φ (Fin.last n) g₀ * ∑ k : Fin (n + 1), c k * φ k g = 0 := by
          rw [hsum (g₀ * g), hsum g, mul_zero, sub_zero]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at hdiff
        have hrewrite :
            (∑ k : Fin (n + 1), (c k * φ k (g₀ * g) - φ (Fin.last n) g₀ * (c k * φ k g))) =
              ∑ k : Fin (n + 1), (c k * (φ k g₀ - φ (Fin.last n) g₀)) * φ k g := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul]
          ring
        rw [hrewrite, Fin.sum_univ_castSucc, sub_self, mul_zero, zero_mul, add_zero] at hdiff
        exact hdiff
      have hprod_zero := monoidHom_sum_eq_zero_of_injective_fin
        (hφ.comp (Fin.castSucc_injective n))
        (fun j : Fin n ↦ c j.castSucc * (φ j.castSucc g₀ - φ (Fin.last n) g₀)) hsub j₀
      exact (mul_eq_zero.mp hprod_zero).resolve_right (sub_ne_zero.mpr hg₀)
    have hlast : c (Fin.last n) = 0 := by
      have hone := hsum 1
      have hinit : ∑ j : Fin n, c j.castSucc * φ j.castSucc 1 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hcast j, zero_mul]
      rw [Fin.sum_univ_castSucc, hinit, zero_add, map_one, mul_one] at hone
      exact hone
    exact Fin.lastCases hlast hcast i

/-- Distinct characters `χ : ι → (G →* Kˣ)` on a finite index type admit no `K`-linear relation. -/
theorem distinct_monoidHom_sum_eq_zero {ι : Type*} [Fintype ι] {χ : ι → (G →* Kˣ)}
    (hχ : Function.Injective χ) (c : ι → K) (hsum : ∀ g : G, ∑ i : ι, c i • (χ i g : K) = 0) :
    ∀ i : ι, c i = 0 := by
  intro i₀
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let φ : Fin (Fintype.card ι) → (G →* K) := fun k ↦ unitCharToMonoidHom (χ (e.symm k))
  have hφ : Function.Injective φ := unitCharToMonoidHom_injective.comp (hχ.comp e.symm.injective)
  have hsum_fin : ∀ g : G, ∑ k : Fin (Fintype.card ι), c (e.symm k) * φ k g = 0 := by
    intro g
    have htr : (∑ k : Fin (Fintype.card ι), c (e.symm k) * φ k g) = ∑ i : ι, c i • (χ i g : K) := by
      refine Fintype.sum_equiv e.symm _ _ fun k ↦ ?_
      simp only [φ, unitCharToMonoidHom, MonoidHom.comp_apply, Units.coeHom_apply, smul_eq_mul]
    rw [htr, hsum g]
  simpa only [Equiv.symm_apply_apply] using
    monoidHom_sum_eq_zero_of_injective_fin hφ (fun k ↦ c (e.symm k)) hsum_fin (e i₀)

/-- Finset form of Artin-Dedekind character independence over an integral domain `K`. -/
theorem distinct_monoidHom_finset_sum_eq_zero (S : Finset (G →* Kˣ)) (c : (G →* Kˣ) → K)
    (hsum : ∀ g : G, ∑ χ ∈ S, c χ • (χ g : K) = 0) : ∀ χ ∈ S, c χ = 0 := by
  intro χ₀ hχ₀
  have hsub : ∀ g : G, ∑ x : S, c x.1 • (x.1 g : K) = 0 := fun g ↦ by
    rw [Finset.univ_eq_attach, Finset.sum_attach S fun ψ ↦ c ψ • (ψ g : K)]
    exact hsum g
  exact distinct_monoidHom_sum_eq_zero Subtype.val_injective (fun x : S ↦ c x.1) hsub ⟨χ₀, hχ₀⟩

/-- Artin-Dedekind theorem: any injective family of characters `G →* Kˣ` is `K`-linearly
independent in `G → K`. -/
theorem distinct_monoidHom_linearIndependent {ι : Type*} {χ : ι → (G →* Kˣ)}
    (hχ : Function.Injective χ) : LinearIndependent K (fun i (g : G) ↦ (χ i g : K)) := by
  rw [linearIndependent_iff']
  intro s c hrel i₀ hi₀
  have hpt : ∀ g : G, ∑ x : s, c x.1 • (χ x.1 g : K) = 0 := fun g ↦ by
    have hg := congr_fun hrel g
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hg
    rw [Finset.univ_eq_attach, Finset.sum_attach s fun j ↦ c j • (χ j g : K)]
    exact hg
  exact distinct_monoidHom_sum_eq_zero (hχ.comp Subtype.val_injective) (fun x : s ↦ c x.1) hpt
    ⟨i₀, hi₀⟩

end ArtinDedekind

section CharZeroMultisetRigidity

private lemma multiset_map_sum_eq_sum_count {β K : Type*} [DecidableEq β] [Semiring K]
    (M : Multiset β) (S : Finset β) (hS : ∀ b ∈ M, b ∈ S) (w : β → K) :
    (M.map w).sum = ∑ b ∈ S, (Multiset.count b M : K) * w b := by
  induction M using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.count_zero, Nat.cast_zero, zero_mul,
      Finset.sum_const_zero]
  | cons a M ih =>
    have haS : a ∈ S := hS a (Multiset.mem_cons_self a M)
    rw [Multiset.map_cons, Multiset.sum_cons, ih fun b hb ↦ hS b (Multiset.mem_cons_of_mem hb)]
    have hsplit : (∑ b ∈ S, (Multiset.count b (a ::ₘ M) : K) * w b) =
        (∑ b ∈ S, (if b = a then w b else 0)) + ∑ b ∈ S, (Multiset.count b M : K) * w b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hba : b = a
      · subst hba
        rw [Multiset.count_cons_self, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
        simp only [↓reduceIte]
      · rw [Multiset.count_cons_of_ne hba]
        simp only [hba, ↓reduceIte, zero_add]
    rw [hsplit, Finset.sum_ite_eq' S a w]
    simp only [haS, ↓reduceIte]

/-- Over a characteristic-zero field `K`, equal pointwise character sums force equal character
multiplicities for every `ψ : G →* Kˣ`. -/
theorem char_count_eq_of_sum_trace_eq {n : ℕ} {G K : Type*} [Monoid G] [Field K] [CharZero K]
    [DecidableEq (G →* Kˣ)] (χ₁ χ₂ : Fin n → (G →* Kˣ))
    (htrace : ∀ g : G, ∑ i : Fin n, (χ₁ i g : K) = ∑ i : Fin n, (χ₂ i g : K)) (ψ : G →* Kˣ) :
    Multiset.count ψ (Multiset.map χ₁ Finset.univ.val) =
      Multiset.count ψ (Multiset.map χ₂ Finset.univ.val) := by
  let M₁ : Multiset (G →* Kˣ) := Multiset.map χ₁ Finset.univ.val
  let M₂ : Multiset (G →* Kˣ) := Multiset.map χ₂ Finset.univ.val
  let S : Finset (G →* Kˣ) := insert ψ (Finset.univ.image χ₁ ∪ Finset.univ.image χ₂)
  have hM₁ : ∀ φ ∈ M₁, φ ∈ S := fun φ hφ ↦ by
    rcases Multiset.mem_map.mp hφ with ⟨i, _, rfl⟩
    exact Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem χ₁ (Finset.mem_univ i)))
  have hM₂ : ∀ φ ∈ M₂, φ ∈ S := fun φ hφ ↦ by
    rcases Multiset.mem_map.mp hφ with ⟨i, _, rfl⟩
    exact Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem χ₂ (Finset.mem_univ i)))
  have hlin : ∀ g : G,
      ∑ φ ∈ S, ((Multiset.count φ M₁ : K) - (Multiset.count φ M₂ : K)) • (φ g : K) = 0 := by
    intro g
    have h₁ : (∑ i : Fin n, (χ₁ i g : K)) = ∑ φ ∈ S, (Multiset.count φ M₁ : K) * (φ g : K) := by
      have hmap : (∑ i : Fin n, (χ₁ i g : K)) = (M₁.map fun φ : G →* Kˣ ↦ (φ g : K)).sum := by
        simp only [M₁, Finset.sum, Multiset.map_map, Function.comp_apply]
      rw [hmap, multiset_map_sum_eq_sum_count M₁ S hM₁]
    have h₂ : (∑ i : Fin n, (χ₂ i g : K)) = ∑ φ ∈ S, (Multiset.count φ M₂ : K) * (φ g : K) := by
      have hmap : (∑ i : Fin n, (χ₂ i g : K)) = (M₂.map fun φ : G →* Kˣ ↦ (φ g : K)).sum := by
        simp only [M₂, Finset.sum, Multiset.map_map, Function.comp_apply]
      rw [hmap, multiset_map_sum_eq_sum_count M₂ S hM₂]
    have hdiff : (∑ φ ∈ S, (Multiset.count φ M₁ : K) * (φ g : K)) -
        (∑ φ ∈ S, (Multiset.count φ M₂ : K) * (φ g : K)) = 0 := by
      rw [← h₁, ← h₂, htrace g, sub_self]
    rw [← Finset.sum_sub_distrib] at hdiff
    convert hdiff using 2 with φ _
    rw [smul_eq_mul, sub_mul]
  have hcoeff := distinct_monoidHom_finset_sum_eq_zero S
    (fun φ ↦ (Multiset.count φ M₁ : K) - (Multiset.count φ M₂ : K))
    hlin ψ (Finset.mem_insert_self ψ _)
  exact Nat.cast_injective (R := K) (sub_eq_zero.mp hcoeff)

/-- Over `[Field K] [CharZero K]`, character tuples with equal pointwise sums have equal
character multisets. -/
theorem multiset_chars_eq_of_sum_trace_eq {n : ℕ} {G K : Type*} [Monoid G] [Field K] [CharZero K]
    (χ₁ χ₂ : Fin n → (G →* Kˣ))
    (htrace : ∀ g : G, ∑ i : Fin n, (χ₁ i g : K) = ∑ i : Fin n, (χ₂ i g : K)) :
    Multiset.map χ₁ Finset.univ.val = Multiset.map χ₂ Finset.univ.val := by
  classical
  exact Multiset.ext.mpr (char_count_eq_of_sum_trace_eq χ₁ χ₂ htrace)

private lemma univ_val_fin_succ (n : ℕ) :
    (Finset.univ : Finset (Fin (n + 1))).val =
      Fin.last n ::ₘ Multiset.map Fin.castSucc (Finset.univ : Finset (Fin n)).val := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) (Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
      true_iff]
    exact Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, trivial, rfl⟩) i
  have hnotmem : Fin.last n ∉ Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, not_exists]
    exact Fin.castSucc_ne_last
  rw [huniv, Finset.insert_val_of_notMem hnotmem, Finset.map_val, Function.Embedding.coeFn_mk]

private def liftPermCastSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) fun j ↦ (σ j).castSucc
  invFun := Fin.lastCases (Fin.last n) fun j ↦ (σ.symm j).castSucc
  left_inv := Fin.lastCases (by simp only [Fin.lastCases_last])
    (fun j ↦ by simp only [Fin.lastCases_castSucc, Equiv.symm_apply_apply])
  right_inv := Fin.lastCases (by simp only [Fin.lastCases_last])
    (fun j ↦ by simp only [Fin.lastCases_castSucc, Equiv.apply_symm_apply])

/-- Two `n`-tuples generate equal multisets iff they differ by `σ : Equiv.Perm (Fin n)`. -/
theorem multiset_map_univ_eq_iff_exists_perm {α : Type*} :
    ∀ {n : ℕ} (f h : Fin n → α),
      Multiset.map f Finset.univ.val = Multiset.map h Finset.univ.val ↔
        ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, f i = h (σ i)
  | 0, _, _ => ⟨fun _ ↦ ⟨1, fun i ↦ Fin.elim0 i⟩, fun _ ↦ rfl⟩
  | n + 1, f, h => by
    constructor
    · intro heq
      classical
      have hmem : f (Fin.last n) ∈ Multiset.map h Finset.univ.val :=
        heq ▸ Multiset.mem_map_of_mem f (Finset.mem_univ (Fin.last n))
      rcases Multiset.mem_map.mp hmem with ⟨k, _, hk⟩
      let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap (Fin.last n) k
      let h' : Fin (n + 1) → α := fun i ↦ h (τ i)
      have h'_last : h' (Fin.last n) = f (Fin.last n) := by
        simp only [h', τ, Equiv.swap_apply_left, hk]
      have hmap_tau : Multiset.map h' Finset.univ.val = Multiset.map h Finset.univ.val := by
        change Multiset.map (h ∘ τ) Finset.univ.val = Multiset.map h Finset.univ.val
        rw [← Multiset.map_map, Multiset.map_univ_val_equiv τ]
      have heq' : Multiset.map f Finset.univ.val = Multiset.map h' Finset.univ.val :=
        heq.trans hmap_tau.symm
      rw [univ_val_fin_succ, Multiset.map_cons, Multiset.map_cons, h'_last,
        Multiset.cons_inj_right, Multiset.map_map, Multiset.map_map] at heq'
      rcases (multiset_map_univ_eq_iff_exists_perm (f ∘ Fin.castSucc) (h' ∘ Fin.castSucc)).mp heq'
        with ⟨σ₀, hσ₀⟩
      refine ⟨(liftPermCastSucc σ₀).trans τ, Fin.lastCases ?_ ?_⟩
      · simp only [Equiv.trans_apply, liftPermCastSucc, Equiv.coe_fn_mk, Fin.lastCases_last]
        exact h'_last.symm
      · intro j
        simp only [Equiv.trans_apply, liftPermCastSucc, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
        exact hσ₀ j
    · rintro ⟨σ, hσ⟩
      have hfun : f = h ∘ σ := funext hσ
      rw [hfun, ← Multiset.map_map, Multiset.map_univ_val_equiv σ]

/-- Permutation form of characteristic-zero character-sum rigidity. -/
theorem exists_perm_chars_eq_of_sum_trace_eq {n : ℕ} {G K : Type*} [Monoid G] [Field K] [CharZero K]
    (χ₁ χ₂ : Fin n → (G →* Kˣ))
    (htrace : ∀ g : G, ∑ i : Fin n, (χ₁ i g : K) = ∑ i : Fin n, (χ₂ i g : K)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, χ₁ i = χ₂ (σ i) :=
  (multiset_map_univ_eq_iff_exists_perm χ₁ χ₂).mp (multiset_chars_eq_of_sum_trace_eq χ₁ χ₂ htrace)

end CharZeroMultisetRigidity

/-! ### 2. `GL_n(K)`-Conjugacy Invariants and Invertible Permutation Matrices -/

section ConjugacyAndPermutations

/-- Two matrix representations `ρ₁ ρ₂ : G →* (Matrix (Fin n) (Fin n) K)ˣ` are `GL_n(K)`-conjugate
if `P * ρ₁ g * P⁻¹ = ρ₂ g` for some `P : (Matrix (Fin n) (Fin n) K)ˣ` and every `g : G`. -/
def IsGLConjugate {n : ℕ} {G K : Type*} [Group G] [Field K]
    (ρ₁ ρ₂ : G →* (Matrix (Fin n) (Fin n) K)ˣ) : Prop :=
  ∃ P : (Matrix (Fin n) (Fin n) K)ˣ, ∀ g : G, P * ρ₁ g * P⁻¹ = ρ₂ g

namespace IsGLConjugate

variable {n : ℕ} {G K : Type*} [Group G] [Field K]
variable {ρ₁ ρ₂ ρ₃ : G →* (Matrix (Fin n) (Fin n) K)ˣ}

/-- `GL_n(K)`-conjugacy of matrix representations is reflexive. -/
theorem refl (ρ : G →* (Matrix (Fin n) (Fin n) K)ˣ) : IsGLConjugate ρ ρ :=
  ⟨1, fun _ ↦ by simp only [one_mul, inv_one, mul_one]⟩

/-- `GL_n(K)`-conjugacy of matrix representations is symmetric. -/
theorem symm (h : IsGLConjugate ρ₁ ρ₂) : IsGLConjugate ρ₂ ρ₁ := by
  rcases h with ⟨P, hP⟩
  refine ⟨P⁻¹, fun g ↦ ?_⟩
  rw [← hP g]
  group

/-- `GL_n(K)`-conjugacy of matrix representations is transitive. -/
theorem trans (h₁₂ : IsGLConjugate ρ₁ ρ₂) (h₂₃ : IsGLConjugate ρ₂ ρ₃) : IsGLConjugate ρ₁ ρ₃ := by
  rcases h₁₂ with ⟨P, hP⟩
  rcases h₂₃ with ⟨Q, hQ⟩
  refine ⟨Q * P, fun g ↦ ?_⟩
  calc
    (Q * P) * ρ₁ g * (Q * P)⁻¹ = Q * (P * ρ₁ g * P⁻¹) * Q⁻¹ := by group
    _ = ρ₃ g := by rw [hP g, hQ g]

/-- `GL_n(K)`-conjugate matrix representations have identical traces on `G`. -/
theorem trace_eq (h : IsGLConjugate ρ₁ ρ₂) (g : G) :
    Matrix.trace (ρ₁ g : Matrix (Fin n) (Fin n) K) =
      Matrix.trace (ρ₂ g : Matrix (Fin n) (Fin n) K) := by
  rcases h with ⟨P, hP⟩
  rw [← hP g, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]

/-- `GL_n(K)`-conjugate matrix representations have identical determinants on `G`. -/
theorem det_eq (h : IsGLConjugate ρ₁ ρ₂) (g : G) :
    Matrix.det (ρ₁ g : Matrix (Fin n) (Fin n) K) =
      Matrix.det (ρ₂ g : Matrix (Fin n) (Fin n) K) := by
  rcases h with ⟨P, hP⟩
  rw [← hP g, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
    mul_right_comm, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, one_mul]

/-- `GL_n(K)`-conjugate matrix representations have identical characteristic polynomials on `G`. -/
theorem charpoly_eq (h : IsGLConjugate ρ₁ ρ₂) (g : G) :
    Matrix.charpoly (ρ₁ g : Matrix (Fin n) (Fin n) K) =
      Matrix.charpoly (ρ₂ g : Matrix (Fin n) (Fin n) K) := by
  rcases h with ⟨P, hP⟩
  rw [← hP g, Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]

end IsGLConjugate

private lemma mul_apply_fin_two {R : Type*} [NonUnitalNonAssocSemiring R]
    (A B : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- Cayley-Hamilton trace-determinant identity `2 * det A = (trace A) ^ 2 - trace (A * A)`. -/
theorem two_mul_det_eq_sq_trace_sub_trace_sq {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    2 * Matrix.det A = Matrix.trace A ^ 2 - Matrix.trace (A * A) := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two,
    mul_apply_fin_two, mul_apply_fin_two]
  ring

/-- Away from characteristic `2`, equal `2 × 2` traces imply equal determinants on `G`. -/
theorem det_rep_eq_of_trace_eq_fin_two {G K : Type*} [Group G] [Field K] [NeZero (2 : K)]
    (ρ₁ ρ₂ : G →* (Matrix (Fin 2) (Fin 2) K)ˣ)
    (htrace : ∀ g : G, Matrix.trace (ρ₁ g : Matrix (Fin 2) (Fin 2) K) =
      Matrix.trace (ρ₂ g : Matrix (Fin 2) (Fin 2) K)) (g : G) :
    Matrix.det (ρ₁ g : Matrix (Fin 2) (Fin 2) K) =
      Matrix.det (ρ₂ g : Matrix (Fin 2) (Fin 2) K) := by
  refine mul_left_cancel₀ (NeZero.ne (2 : K)) ?_
  rw [two_mul_det_eq_sq_trace_sub_trace_sq, two_mul_det_eq_sq_trace_sub_trace_sq]
  have hsq₁ : (ρ₁ g : Matrix (Fin 2) (Fin 2) K) * (ρ₁ g : Matrix (Fin 2) (Fin 2) K) =
      (ρ₁ (g * g) : Matrix (Fin 2) (Fin 2) K) := by rw [map_mul, Units.val_mul]
  have hsq₂ : (ρ₂ g : Matrix (Fin 2) (Fin 2) K) * (ρ₂ g : Matrix (Fin 2) (Fin 2) K) =
      (ρ₂ (g * g) : Matrix (Fin 2) (Fin 2) K) := by rw [map_mul, Units.val_mul]
  rw [hsq₁, hsq₂, htrace g, htrace (g * g)]

/-- Away from characteristic `2`, equal `2 × 2` traces imply equal characteristic polynomials. -/
theorem charpoly_rep_eq_of_trace_eq_fin_two {G K : Type*} [Group G] [Field K] [NeZero (2 : K)]
    (ρ₁ ρ₂ : G →* (Matrix (Fin 2) (Fin 2) K)ˣ)
    (htrace : ∀ g : G, Matrix.trace (ρ₁ g : Matrix (Fin 2) (Fin 2) K) =
      Matrix.trace (ρ₂ g : Matrix (Fin 2) (Fin 2) K)) (g : G) :
    Matrix.charpoly (ρ₁ g : Matrix (Fin 2) (Fin 2) K) =
      Matrix.charpoly (ρ₂ g : Matrix (Fin 2) (Fin 2) K) := by
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, htrace g,
    det_rep_eq_of_trace_eq_fin_two ρ₁ ρ₂ htrace g]

/-- The `n × n` permutation matrix associated with `σ : Equiv.Perm (Fin n)` over `K`. -/
def permMat (K : Type*) [Zero K] [One K] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ if σ i = j then 1 else 0

@[scoped simp] theorem permMat_apply (K : Type*) [Zero K] [One K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMat K σ i j = if σ i = j then 1 else 0 := rfl

/-- The permutation matrix of the identity permutation is `1`. -/
theorem permMat_one (K : Type*) [Semiring K] (n : ℕ) :
    permMat K (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j
  rw [permMat_apply, Equiv.Perm.coe_one, id_eq, Matrix.one_apply]

/-- Multiplication of permutation matrices satisfies `P_σ * P_τ = P_{σ.trans τ}`. -/
theorem permMat_mul (K : Type*) [Semiring K] {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permMat K σ * permMat K τ = permMat K (σ.trans τ) := by
  ext i j
  rw [Matrix.mul_apply, permMat_apply]
  have hsum : (∑ k : Fin n, permMat K σ i k * permMat K τ k j) =
      ∑ k : Fin n, if k = σ i then permMat K τ k j else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [permMat_apply]
    by_cases hk : σ i = k
    · subst hk
      simp only [↓reduceIte, one_mul]
    · simp only [hk, Ne.symm hk, ↓reduceIte, zero_mul]
  rw [hsum, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, permMat_apply, Equiv.trans_apply]
  rfl

/-- Conjugating `Matrix.diagonal d` by `permMat K σ` permutes the diagonal via `d ∘ σ`. -/
theorem permMat_diagonal_conj {K : Type*} [Semiring K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (d : Fin n → K) :
    permMat K σ * Matrix.diagonal d * permMat K σ.symm =
      Matrix.diagonal fun i ↦ d (σ i) := by
  ext i j
  rw [Matrix.mul_apply]
  have hsum : (∑ k : Fin n, (permMat K σ * Matrix.diagonal d) i k * permMat K σ.symm k j) =
      ∑ k : Fin n, if k = σ i then d (σ i) * permMat K σ.symm k j else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, permMat_apply]
    by_cases hk : σ i = k
    · subst hk
      simp only [↓reduceIte, one_mul]
    · simp only [hk, Ne.symm hk, ↓reduceIte, zero_mul]
  rw [hsum, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, permMat_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [Equiv.symm_apply_apply, ↓reduceIte, mul_one]
  · have hsymm : σ.symm (σ i) ≠ j := by simpa only [Equiv.symm_apply_apply] using hij
    simp only [hsymm, hij, ↓reduceIte, mul_zero]

/-- The invertible `n × n` matrix unit associated with `σ : Equiv.Perm (Fin n)`. -/
def permGLUnit (K : Type*) [Semiring K] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Matrix (Fin n) (Fin n) K)ˣ where
  val := permMat K σ
  inv := permMat K σ.symm
  val_inv := (permMat_mul K σ σ.symm).trans (Equiv.self_trans_symm σ ▸ permMat_one K n)
  inv_val := (permMat_mul K σ.symm σ).trans (Equiv.symm_trans_self σ ▸ permMat_one K n)

@[scoped simp] theorem coe_permGLUnit (K : Type*) [Semiring K] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((permGLUnit K σ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) =
      permMat K σ := rfl

/-- The inverse of `permGLUnit K σ` is `permGLUnit K σ.symm`. -/
theorem permGLUnit_inv (K : Type*) [Semiring K] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permGLUnit K σ)⁻¹ = permGLUnit K σ.symm := Units.ext rfl

end ConjugacyAndPermutations

/-! ### 3. Split Semisimple Matrix Lifts and Brauer-Nesbitt Conjugacy Rigidity -/

/-- A split semisimple `n`-dimensional matrix lift of `G` over `K`, given by `n` characters. -/
structure SplitSemisimpleLift (n : ℕ) (G K : Type*) [Group G] [Field K] where
  /-- The ordered `n`-tuple of `1`-dimensional characters forming the diagonal entries. -/
  chars : Fin n → (G →* Kˣ)

namespace SplitSemisimpleLift

variable {n : ℕ} {G K : Type*} [Group G] [Field K]

/-- Extensionality for `SplitSemisimpleLift`. -/
theorem ext {L₁ L₂ : SplitSemisimpleLift n G K} (h : ∀ i : Fin n, L₁.chars i = L₂.chars i) :
    L₁ = L₂ := by
  cases L₁
  cases L₂
  exact congrArg mk (funext h)

/-- The diagonal invertible matrix representation `G →* (Matrix (Fin n) (Fin n) K)ˣ` of `L`. -/
def toGLRep (L : SplitSemisimpleLift n G K) : G →* (Matrix (Fin n) (Fin n) K)ˣ where
  toFun g :=
    { val := Matrix.diagonal fun i ↦ (L.chars i g : K)
      inv := Matrix.diagonal fun i ↦ (L.chars i g : K)⁻¹
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one (n := Fin n) (α := K) with i
        exact mul_inv_cancel₀ (Units.ne_zero (L.chars i g))
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one (n := Fin n) (α := K) with i
        exact inv_mul_cancel₀ (Units.ne_zero (L.chars i g)) }
  map_one' := Units.ext (by
    change (Matrix.diagonal fun i : Fin n ↦ (L.chars i 1 : K)) = 1
    simp only [map_one, Units.val_one, Matrix.diagonal_one])
  map_mul' g h := Units.ext (by
    change (Matrix.diagonal fun i : Fin n ↦ (L.chars i (g * h) : K)) =
      (Matrix.diagonal fun i : Fin n ↦ (L.chars i g : K)) *
        Matrix.diagonal fun i : Fin n ↦ (L.chars i h : K)
    simp only [map_mul, Units.val_mul, Matrix.diagonal_mul_diagonal])

@[scoped simp] theorem coe_toGLRep_apply (L : SplitSemisimpleLift n G K) (g : G) :
    ((L.toGLRep g : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal fun i ↦ (L.chars i g : K) := rfl

/-- The trace of `L.toGLRep g` is `∑ i, (L.chars i g : K)`. -/
theorem trace_toGLRep (L : SplitSemisimpleLift n G K) (g : G) :
    Matrix.trace (L.toGLRep g : Matrix (Fin n) (Fin n) K) = ∑ i : Fin n, (L.chars i g : K) := by
  rw [coe_toGLRep_apply, Matrix.trace_diagonal]

/-- The determinant of `L.toGLRep g` is `∏ i, (L.chars i g : K)`. -/
theorem det_toGLRep (L : SplitSemisimpleLift n G K) (g : G) :
    Matrix.det (L.toGLRep g : Matrix (Fin n) (Fin n) K) = ∏ i : Fin n, (L.chars i g : K) := by
  rw [coe_toGLRep_apply, Matrix.det_diagonal]

/-- The characteristic polynomial of `L.toGLRep g` is `∏ i, (X - C (L.chars i g : K))`. -/
theorem charpoly_toGLRep (L : SplitSemisimpleLift n G K) (g : G) :
    Matrix.charpoly (L.toGLRep g : Matrix (Fin n) (Fin n) K) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (L.chars i g : K)) := by
  rw [coe_toGLRep_apply, Matrix.charpoly_diagonal]

/-- Every split semisimple diagonal matrix lift has abelian image. -/
theorem commute_toGLRep (L : SplitSemisimpleLift n G K) (g h : G) :
    L.toGLRep g * L.toGLRep h = L.toGLRep h * L.toGLRep g := by
  apply Units.ext
  simp only [Units.val_mul, coe_toGLRep_apply, Matrix.diagonal_mul_diagonal, mul_comm]

/-- Reindexing the character components of `L` along `σ : Equiv.Perm (Fin n)`. -/
def reindex (L : SplitSemisimpleLift n G K) (σ : Equiv.Perm (Fin n)) : SplitSemisimpleLift n G K :=
  ⟨fun i ↦ L.chars (σ i)⟩

@[scoped simp] theorem reindex_chars (L : SplitSemisimpleLift n G K) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : (L.reindex σ).chars i = L.chars (σ i) := rfl

/-- Conjugation by `permGLUnit K σ` intertwines `L.toGLRep` with `(L.reindex σ).toGLRep`. -/
theorem permGLUnit_conj_toGLRep (L : SplitSemisimpleLift n G K) (σ : Equiv.Perm (Fin n)) (g : G) :
    permGLUnit K σ * L.toGLRep g * (permGLUnit K σ)⁻¹ = (L.reindex σ).toGLRep g := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, permGLUnit_inv, coe_permGLUnit, coe_permGLUnit,
    coe_toGLRep_apply, coe_toGLRep_apply, permMat_diagonal_conj]
  rfl

/-- Reindexing the character tuple yields a `GL_n(K)`-conjugate representation. -/
theorem isGLConjugate_reindex (L : SplitSemisimpleLift n G K) (σ : Equiv.Perm (Fin n)) :
    IsGLConjugate L.toGLRep (L.reindex σ).toGLRep :=
  ⟨permGLUnit K σ, L.permGLUnit_conj_toGLRep σ⟩

/-- Equal character multisets imply `GL_n(K)`-conjugacy of `SplitSemisimpleLift` representations. -/
theorem perm_conjugate_of_multiset_eq (L₁ L₂ : SplitSemisimpleLift n G K)
    (h : Multiset.map L₁.chars Finset.univ.val = Multiset.map L₂.chars Finset.univ.val) :
    IsGLConjugate L₁.toGLRep L₂.toGLRep := by
  rcases (multiset_map_univ_eq_iff_exists_perm L₁.chars L₂.chars).mp h with ⟨σ, hσ⟩
  have hL : L₁ = L₂.reindex σ := ext hσ
  rw [hL]
  exact (L₂.isGLConjugate_reindex σ).symm

/-- Brauer-Nesbitt conjugacy rigidity in characteristic zero: two `SplitSemisimpleLift n G K`
representations are `GL_n(K)`-conjugate if and only if their traces agree on all of `G`. -/
theorem conjugate_iff_trace_eq [CharZero K] (L₁ L₂ : SplitSemisimpleLift n G K) :
    IsGLConjugate L₁.toGLRep L₂.toGLRep ↔
      ∀ g : G, Matrix.trace (L₁.toGLRep g : Matrix (Fin n) (Fin n) K) =
        Matrix.trace (L₂.toGLRep g : Matrix (Fin n) (Fin n) K) := by
  refine ⟨IsGLConjugate.trace_eq, fun htr ↦ perm_conjugate_of_multiset_eq L₁ L₂ ?_⟩
  exact multiset_chars_eq_of_sum_trace_eq L₁.chars L₂.chars fun g ↦ by
    simpa only [trace_toGLRep] using htr g

/-- In characteristic zero, character multiset equality is equivalent to `GL_n(K)`-conjugacy. -/
theorem multiset_eq_iff_isGLConjugate [CharZero K] (L₁ L₂ : SplitSemisimpleLift n G K) :
    Multiset.map L₁.chars Finset.univ.val = Multiset.map L₂.chars Finset.univ.val ↔
      IsGLConjugate L₁.toGLRep L₂.toGLRep :=
  ⟨perm_conjugate_of_multiset_eq L₁ L₂, fun hconj ↦
    multiset_chars_eq_of_sum_trace_eq L₁.chars L₂.chars fun g ↦ by
      simpa only [trace_toGLRep] using hconj.trace_eq g⟩

end SplitSemisimpleLift

section SplitLiftProducers

/-- The trivial `n`-dimensional split semisimple matrix lift `1 ⊕ ⋯ ⊕ 1`. -/
def trivialSplitLift (n : ℕ) (G K : Type*) [Group G] [Field K] : SplitSemisimpleLift n G K where
  chars _ := 1

@[scoped simp] theorem trivialSplitLift_chars (n : ℕ) (G K : Type*) [Group G] [Field K]
    (i : Fin n) : (trivialSplitLift n G K).chars i = 1 := rfl

/-- The matrix representation attached to `trivialSplitLift` maps every group element to `1`. -/
theorem trivialSplitLift_toGLRep_apply (n : ℕ) (G K : Type*) [Group G] [Field K] (g : G) :
    (trivialSplitLift n G K).toGLRep g = 1 := by
  apply Units.ext
  simp only [SplitSemisimpleLift.coe_toGLRep_apply, trivialSplitLift_chars, MonoidHom.one_apply,
    Units.val_one, Matrix.diagonal_one]

/-- The trace of `trivialSplitLift n G K` at every `g : G` equals `(n : K)`. -/
theorem trace_trivialSplitLift (n : ℕ) (G K : Type*) [Group G] [Field K] (g : G) :
    Matrix.trace ((trivialSplitLift n G K).toGLRep g : Matrix (Fin n) (Fin n) K) = (n : K) := by
  rw [SplitSemisimpleLift.trace_toGLRep]
  simp only [trivialSplitLift_chars, MonoidHom.one_apply, Units.val_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The determinant of `trivialSplitLift n G K` at every `g : G` equals `1`. -/
theorem det_trivialSplitLift (n : ℕ) (G K : Type*) [Group G] [Field K] (g : G) :
    Matrix.det ((trivialSplitLift n G K).toGLRep g : Matrix (Fin n) (Fin n) K) = 1 := by
  rw [SplitSemisimpleLift.det_toGLRep]
  simp only [trivialSplitLift_chars, MonoidHom.one_apply, Units.val_one, Finset.prod_const_one]

/-- The characteristic polynomial of `trivialSplitLift n G K` at every `g : G` is `(X - 1) ^ n`. -/
theorem charpoly_trivialSplitLift (n : ℕ) (G K : Type*) [Group G] [Field K] (g : G) :
    Matrix.charpoly ((trivialSplitLift n G K).toGLRep g : Matrix (Fin n) (Fin n) K) =
      (Polynomial.X - 1) ^ n := by
  rw [SplitSemisimpleLift.charpoly_toGLRep]
  simp only [trivialSplitLift_chars, MonoidHom.one_apply, Units.val_one, map_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The unimodular `2`-dimensional split lift `χ ⊕ χ⁻¹` attached to `χ : G →* Kˣ`. -/
def cyclotomicPairLift {G K : Type*} [Group G] [Field K] (χ : G →* Kˣ) :
    SplitSemisimpleLift 2 G K := ⟨![χ, χ⁻¹]⟩

@[scoped simp] theorem cyclotomicPairLift_chars_zero {G K : Type*} [Group G] [Field K]
    (χ : G →* Kˣ) : (cyclotomicPairLift χ).chars 0 = χ := rfl

@[scoped simp] theorem cyclotomicPairLift_chars_one {G K : Type*} [Group G] [Field K]
    (χ : G →* Kˣ) : (cyclotomicPairLift χ).chars 1 = χ⁻¹ := rfl

/-- The trace of `cyclotomicPairLift χ` at `g : G` is `(χ g : K) + (χ g : K)⁻¹`. -/
theorem trace_cyclotomicPairLift {G K : Type*} [Group G] [Field K] (χ : G →* Kˣ) (g : G) :
    Matrix.trace ((cyclotomicPairLift χ).toGLRep g : Matrix (Fin 2) (Fin 2) K) =
      (χ g : K) + (χ g : K)⁻¹ := by
  rw [SplitSemisimpleLift.trace_toGLRep, Fin.sum_univ_two, cyclotomicPairLift_chars_zero,
    cyclotomicPairLift_chars_one, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]

/-- The determinant of `cyclotomicPairLift χ` at every `g : G` is `1`. -/
theorem det_cyclotomicPairLift {G K : Type*} [Group G] [Field K] (χ : G →* Kˣ) (g : G) :
    Matrix.det ((cyclotomicPairLift χ).toGLRep g : Matrix (Fin 2) (Fin 2) K) = 1 := by
  rw [SplitSemisimpleLift.det_toGLRep, Fin.prod_univ_two, cyclotomicPairLift_chars_zero,
    cyclotomicPairLift_chars_one, MonoidHom.inv_apply, Units.mul_inv]

/-- Characteristic polynomial of `cyclotomicPairLift χ` at `g : G`. -/
theorem charpoly_cyclotomicPairLift {G K : Type*} [Group G] [Field K] (χ : G →* Kˣ) (g : G) :
    Matrix.charpoly ((cyclotomicPairLift χ).toGLRep g : Matrix (Fin 2) (Fin 2) K) =
      (Polynomial.X - Polynomial.C (χ g : K)) * (Polynomial.X - Polynomial.C (χ g : K)⁻¹) := by
  rw [SplitSemisimpleLift.charpoly_toGLRep, Fin.prod_univ_two, cyclotomicPairLift_chars_zero,
    cyclotomicPairLift_chars_one, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]

/-- `cyclotomicPairLift χ` and `cyclotomicPairLift χ⁻¹` are `GL_2(K)`-conjugate via `swap 0 1`. -/
theorem cyclotomicPairLift_inv_isGLConjugate {G K : Type*} [Group G] [Field K] (χ : G →* Kˣ) :
    IsGLConjugate (cyclotomicPairLift χ).toGLRep (cyclotomicPairLift χ⁻¹).toGLRep := by
  let _ : CommGroup Kˣ := inferInstance
  let _ : CommGroup (G →* Kˣ) := inferInstance
  have hre : (cyclotomicPairLift χ).reindex (Equiv.swap 0 1) = cyclotomicPairLift χ⁻¹ := by
    refine SplitSemisimpleLift.ext fun i ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, SplitSemisimpleLift.reindex_chars, Equiv.swap_apply_left,
        cyclotomicPairLift_chars_one, cyclotomicPairLift_chars_zero]
    · simp only [Fin.mk_one, SplitSemisimpleLift.reindex_chars, Equiv.swap_apply_right,
        cyclotomicPairLift_chars_zero, cyclotomicPairLift_chars_one, inv_inv]
  rw [← hre]
  exact (cyclotomicPairLift χ).isGLConjugate_reindex (Equiv.swap 0 1)

end SplitLiftProducers

/-! ### 4. Irreducible Non-Abelian `2 × 2` Representations and Burnside-Schur Rigidity -/

/-- A `2`-dimensional representation `rep : G →* (Matrix (Fin 2) (Fin 2) K)ˣ` with scalar
commutant in `Matrix (Fin 2) (Fin 2) K`. -/
structure IrreducibleTwoRep (G K : Type*) [Group G] [Field K] where
  /-- The underlying `2 × 2` matrix representation of `G` over `K`. -/
  rep : G →* (Matrix (Fin 2) (Fin 2) K)ˣ
  /-- Every matrix commuting with `rep g` for all `g : G` is scalar. -/
  centralizer_eq_scalars :
    ∀ M : Matrix (Fin 2) (Fin 2) K,
      (∀ g : G, M * (rep g : Matrix (Fin 2) (Fin 2) K) = (rep g : Matrix (Fin 2) (Fin 2) K) * M) →
      ∃ c : K, M = Matrix.scalar (Fin 2) c

namespace IrreducibleTwoRep

variable {G K : Type*} [Group G] [Field K]

/-- Conjugating an `IrreducibleTwoRep` by an invertible `2 × 2` matrix unit `P`. -/
def conj (R : IrreducibleTwoRep G K) (P : (Matrix (Fin 2) (Fin 2) K)ˣ) : IrreducibleTwoRep G K where
  rep :=
    { toFun g := P * R.rep g * P⁻¹
      map_one' := by simp only [map_one, mul_one, mul_inv_cancel]
      map_mul' g h := by
        rw [map_mul]
        group }
  centralizer_eq_scalars M hM := by
    let N : Matrix (Fin 2) (Fin 2) K := Units.val P⁻¹ * M * Units.val P
    have hN : ∀ g : G, N * Units.val (R.rep g) = Units.val (R.rep g) * N := fun g ↦ by
      have hg : M * (Units.val P * Units.val (R.rep g) * Units.val P⁻¹) =
          (Units.val P * Units.val (R.rep g) * Units.val P⁻¹) * M := by
        simpa only [MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul] using hM g
      calc
        N * Units.val (R.rep g)
          = Units.val P⁻¹ * (M * (Units.val P * Units.val (R.rep g) * Units.val P⁻¹)) *
              Units.val P := by
            dsimp only [N]
            simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
        _ = Units.val P⁻¹ * ((Units.val P * Units.val (R.rep g) * Units.val P⁻¹) * M) *
              Units.val P := by rw [hg]
        _ = Units.val (R.rep g) * N := by
            dsimp only [N]
            rw [← Matrix.mul_assoc (Units.val P⁻¹), ← Matrix.mul_assoc (Units.val P⁻¹),
              ← Matrix.mul_assoc (Units.val P⁻¹), Units.inv_mul, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
    rcases R.centralizer_eq_scalars N hN with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hMP : M = Units.val P * N * Units.val P⁻¹ := by
      dsimp only [N]
      rw [← Matrix.mul_assoc (Units.val P), ← Matrix.mul_assoc (Units.val P),
        Units.mul_inv, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [hMP, hc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Units.mul_inv, Matrix.smul_one_eq_diagonal]

@[scoped simp] theorem conj_rep_apply (R : IrreducibleTwoRep G K) (P : (Matrix (Fin 2) (Fin 2) K)ˣ)
    (g : G) : (R.conj P).rep g = P * R.rep g * P⁻¹ := rfl

/-- `R.rep` and `(R.conj P).rep` are `GL_2(K)`-conjugate. -/
theorem isGLConjugate_conj (R : IrreducibleTwoRep G K) (P : (Matrix (Fin 2) (Fin 2) K)ˣ) :
    IsGLConjugate R.rep (R.conj P).rep := ⟨P, fun _ ↦ rfl⟩

/-- Every `IrreducibleTwoRep` has non-abelian image inside `(Matrix (Fin 2) (Fin 2) K)ˣ`. -/
theorem exists_mul_ne_mul (R : IrreducibleTwoRep G K) :
    ∃ g h : G, R.rep g * R.rep h ≠ R.rep h * R.rep g := by
  by_contra hab
  push Not at hab
  have hrep_scalar : ∀ h : G, ∃ c : K, Units.val (R.rep h) = Matrix.scalar (Fin 2) c := fun h ↦
    R.centralizer_eq_scalars (R.rep h : Matrix (Fin 2) (Fin 2) K) fun g ↦ by
      simpa only [Units.val_mul] using congr_arg Units.val (hab h g)
  let E₀₀ : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, 0], ![0, 0]]
  have hE₀₀_comm : ∀ g : G, E₀₀ * Units.val (R.rep g) = Units.val (R.rep g) * E₀₀ := fun g ↦ by
    rcases hrep_scalar g with ⟨c, hc⟩
    rw [hc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
  rcases R.centralizer_eq_scalars E₀₀ hE₀₀_comm with ⟨c, hc⟩
  have h00 : (1 : K) = c := by
    simpa only [E₀₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq] using congr_fun (congr_fun hc 0) 0
  have h11 : (0 : K) = c := by
    simpa only [E₀₀, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.scalar_apply, Matrix.diagonal_apply_eq] using congr_fun (congr_fun hc 1) 1
  exact one_ne_zero (h00.trans h11.symm)

/-- Any group `G` admitting an `IrreducibleTwoRep` over `K` is non-abelian. -/
theorem exists_group_mul_ne_mul (R : IrreducibleTwoRep G K) : ∃ g h : G, g * h ≠ h * g := by
  rcases R.exists_mul_ne_mul with ⟨g, h, hne⟩
  refine ⟨g, h, fun heq ↦ hne ?_⟩
  rw [← map_mul, ← map_mul, heq]

/-- No `IrreducibleTwoRep` is `GL_2(K)`-conjugate to any `SplitSemisimpleLift 2 G K`. -/
theorem not_isGLConjugate_splitSemisimpleLift (R : IrreducibleTwoRep G K)
    (L : SplitSemisimpleLift 2 G K) : ¬ IsGLConjugate R.rep L.toGLRep := by
  rintro ⟨P, hP⟩
  rcases R.exists_mul_ne_mul with ⟨g, h, hne⟩
  apply hne
  have hconj_eq : P * (R.rep g * R.rep h) * P⁻¹ = P * (R.rep h * R.rep g) * P⁻¹ := by
    calc
      P * (R.rep g * R.rep h) * P⁻¹ = (P * R.rep g * P⁻¹) * (P * R.rep h * P⁻¹) := by group
      _ = L.toGLRep g * L.toGLRep h := by rw [hP g, hP h]
      _ = L.toGLRep h * L.toGLRep g := L.commute_toGLRep g h
      _ = (P * R.rep h * P⁻¹) * (P * R.rep g * P⁻¹) := by rw [hP g, hP h]
      _ = P * (R.rep h * R.rep g) * P⁻¹ := by group
  calc
    R.rep g * R.rep h = P⁻¹ * (P * (R.rep g * R.rep h) * P⁻¹) * P := by group
    _ = P⁻¹ * (P * (R.rep h * R.rep g) * P⁻¹) * P := by rw [hconj_eq]
    _ = R.rep h * R.rep g := by group

/-- Every `R`-invariant idempotent `P * P = P` in `Matrix (Fin 2) (Fin 2) K` is `0` or `1`. -/
theorem invariant_idempotent_eq_zero_or_one (R : IrreducibleTwoRep G K)
    (P : Matrix (Fin 2) (Fin 2) K) (hidem : P * P = P)
    (hinv : ∀ g : G,
      P * (R.rep g : Matrix (Fin 2) (Fin 2) K) = (R.rep g : Matrix (Fin 2) (Fin 2) K) * P) :
    P = 0 ∨ P = 1 := by
  rcases R.centralizer_eq_scalars P hinv with ⟨c, rfl⟩
  have hc_idem : c * c = c := by
    simpa only [Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
      using congr_fun (congr_fun hidem 0) 0
  have hmul : c * (c - 1) = 0 := by
    calc
      c * (c - 1) = c * c - c := by ring
      _ = 0 := sub_eq_zero.mpr hc_idem
  rcases mul_eq_zero.mp hmul with rfl | hc1
  · exact Or.inl (map_zero _)
  · rw [sub_eq_zero.mp hc1, map_one]
    exact Or.inr rfl

/-- An `IrreducibleTwoRep` admits no invariant idempotent projection `P * P = P` of rank `1`. -/
theorem not_invariant_idempotent_rank_one (R : IrreducibleTwoRep G K)
    (P : Matrix (Fin 2) (Fin 2) K) (hidem : P * P = P)
    (hinv : ∀ g : G,
      P * (R.rep g : Matrix (Fin 2) (Fin 2) K) = (R.rep g : Matrix (Fin 2) (Fin 2) K) * P) :
    P.rank ≠ 1 := by
  rcases R.invariant_idempotent_eq_zero_or_one P hidem hinv with rfl | rfl
  · rw [Matrix.rank_zero]
    exact Nat.zero_ne_one
  · rw [Matrix.rank_one, Fintype.card_fin]
    decide

/-- Every endomorphism of an `IrreducibleTwoRep` equals `Matrix.scalar (Fin 2) c` for a unique
scalar `c : K`. -/
theorem intertwiner_self_unique (R : IrreducibleTwoRep G K) (M : Matrix (Fin 2) (Fin 2) K)
    (hM : ∀ g : G,
      M * (R.rep g : Matrix (Fin 2) (Fin 2) K) = (R.rep g : Matrix (Fin 2) (Fin 2) K) * M) :
    ∃! c : K, M = Matrix.scalar (Fin 2) c := by
  rcases R.centralizer_eq_scalars M hM with ⟨c, hc⟩
  refine ⟨c, hc, fun d hd ↦ ?_⟩
  simpa only [Matrix.scalar_apply, Matrix.diagonal_apply_eq] using
    (congr_fun (congr_fun (hc.symm.trans hd) 0) 0).symm

/-- Schur uniqueness of intertwiners: if `P` conjugates `R.rep` to `ρ₂`, every intertwiner `T`
between `R.rep` and `ρ₂` equals `c • P` for a unique `c : K`. -/
theorem intertwiner_eq_smul_of_conj (R : IrreducibleTwoRep G K)
    {ρ₂ : G →* (Matrix (Fin 2) (Fin 2) K)ˣ} (P : (Matrix (Fin 2) (Fin 2) K)ˣ)
    (hP : ∀ g : G, P * R.rep g * P⁻¹ = ρ₂ g) (T : Matrix (Fin 2) (Fin 2) K)
    (hT : ∀ g : G,
      T * (R.rep g : Matrix (Fin 2) (Fin 2) K) = (ρ₂ g : Matrix (Fin 2) (Fin 2) K) * T) :
    ∃! c : K, T = c • (P : Matrix (Fin 2) (Fin 2) K) := by
  let M : Matrix (Fin 2) (Fin 2) K := Units.val P⁻¹ * T
  have hM : ∀ g : G, M * Units.val (R.rep g) = Units.val (R.rep g) * M := fun g ↦ by
    have hPg : Units.val P⁻¹ * Units.val (ρ₂ g) = Units.val (R.rep g) * Units.val P⁻¹ := by
      rw [← hP g, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Units.inv_mul, Matrix.one_mul]
    calc
      M * Units.val (R.rep g) = Units.val P⁻¹ * (T * Units.val (R.rep g)) := by
        rw [Matrix.mul_assoc]
      _ = Units.val P⁻¹ * (Units.val (ρ₂ g) * T) := by rw [hT g]
      _ = (Units.val P⁻¹ * Units.val (ρ₂ g)) * T := by rw [Matrix.mul_assoc]
      _ = Units.val (R.rep g) * M := by rw [hPg, Matrix.mul_assoc]
  rcases R.intertwiner_self_unique M hM with ⟨c, hc, huniq⟩
  refine ⟨c, ?_, fun d hd ↦ huniq d ?_⟩
  · calc
      T = Units.val P * M := by
        dsimp only [M]
        rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      _ = Units.val P * Matrix.scalar (Fin 2) c := by rw [hc]
      _ = c • Units.val P := by
        rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one]
  · calc
      M = Units.val P⁻¹ * (d • Units.val P) := by
        dsimp only [M]
        rw [hd]
      _ = d • (Units.val P⁻¹ * Units.val P) := by rw [Matrix.mul_smul]
      _ = Matrix.scalar (Fin 2) d := by
        rw [Units.inv_mul, Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]

end IrreducibleTwoRep

/-! ### 5. Concrete Non-Abelian `2 × 2` Ground Producers (`D_4` and `GL_2(K)`) -/

section ConcreteIrreducibleTwoProducers

private lemma matrix_fin_two_ext {α : Type*} {M N : Matrix (Fin 2) (Fin 2) α}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private lemma matrix_fin_two_eq_scalar {R : Type*} [Semiring R] (M : Matrix (Fin 2) (Fin 2) R)
    (c : R) (h00 : M 0 0 = c) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) (h11 : M 1 1 = c) :
    M = Matrix.scalar (Fin 2) c := matrix_fin_two_ext h00 h01 h10 h11

private lemma zpow_zmod_val_eq_zpow {n : ℕ} [NeZero n] {H : Type*} [Group H]
    {R : H} (hRn : R ^ n = 1) (a : ℤ) : R ^ ((a : ZMod n).val : ℤ) = R ^ a := by
  have hRn_int : R ^ (n : ℤ) = 1 := by simpa only [zpow_natCast] using hRn
  calc
    R ^ ((a : ZMod n).val : ℤ) = R ^ (a % (n : ℤ)) := by rw [ZMod.val_intCast]
    _ = (R ^ (n : ℤ)) ^ (a / (n : ℤ)) * R ^ (a % (n : ℤ)) := by rw [hRn_int, one_zpow, one_mul]
    _ = R ^ ((n : ℤ) * (a / (n : ℤ)) + a % (n : ℤ)) := by rw [← zpow_mul, ← zpow_add]
    _ = R ^ a := by rw [Int.mul_ediv_add_emod a (n : ℤ)]

private lemma conj_involution_pow {H : Type*} [Group H] {R S : H}
    (hS2 : S * S = 1) (hSR : S * R = R⁻¹ * S) : ∀ k : ℕ, R ^ k * S = S * (R ^ (k : ℤ))⁻¹
  | 0 => by simp only [pow_zero, one_mul, Nat.cast_zero, zpow_zero, inv_one, mul_one]
  | k + 1 => by
    have hRS : R * S = S * R⁻¹ := by
      calc
        R * S = ((S * S) * R) * S := by rw [hS2, one_mul]
        _ = S * (S * R) * S := by group
        _ = S * (R⁻¹ * S) * S := by rw [hSR]
        _ = S * R⁻¹ * (S * S) := by group
        _ = S * R⁻¹ := by rw [hS2, mul_one]
    calc
      R ^ (k + 1) * S = (R ^ k * S) * R⁻¹ := by rw [pow_succ, mul_assoc, hRS, mul_assoc]
      _ = (S * (R ^ (k : ℤ))⁻¹) * R⁻¹ := by rw [conj_involution_pow hS2 hSR k]
      _ = S * (R ^ ((k + 1 : ℕ) : ℤ))⁻¹ := by
        rw [Nat.cast_add, Nat.cast_one, zpow_add, zpow_one]
        group

/-- Universal lifting homomorphism `DihedralGroup n →* H` for `[NeZero n]` from `R^n = 1`,
`S^2 = 1`, and `S * R = R⁻¹ * S`. -/
def dihedralLift {n : ℕ} [NeZero n] {H : Type*} [Group H] (R S : H)
    (hRn : R ^ n = 1) (hS2 : S * S = 1) (hSR : S * R = R⁻¹ * S) : DihedralGroup n →* H where
  toFun
    | DihedralGroup.r i => R ^ i.val
    | DihedralGroup.sr i => S * R ^ i.val
  map_one' := by
    change R ^ (0 : ZMod n).val = 1
    rw [ZMod.val_zero, pow_zero]
  map_mul' x y := by
    have hzpow : ∀ i : ZMod n, R ^ i.val = R ^ (i.val : ℤ) := fun i ↦ (zpow_natCast R i.val).symm
    cases x with
    | r i =>
      cases y with
      | r j =>
        change R ^ (i + j).val = R ^ i.val * R ^ j.val
        have hij : (i + j : ZMod n) = (((i.val : ℤ) + (j.val : ℤ) : ℤ) : ZMod n) := by
          simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [hzpow, hzpow, hzpow, hij, zpow_zmod_val_eq_zpow hRn, zpow_add]
      | sr j =>
        change S * R ^ (j - i).val = R ^ i.val * (S * R ^ j.val)
        rw [← mul_assoc, conj_involution_pow hS2 hSR i.val, mul_assoc, hzpow, hzpow]
        congr 1
        have hji : (j - i : ZMod n) = (((j.val : ℤ) - (i.val : ℤ) : ℤ) : ZMod n) := by
          simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [hji, zpow_zmod_val_eq_zpow hRn, sub_eq_neg_add, zpow_add, zpow_neg]
    | sr i =>
      cases y with
      | r j =>
        change S * R ^ (i + j).val = (S * R ^ i.val) * R ^ j.val
        rw [mul_assoc, hzpow, hzpow, hzpow]
        congr 1
        have hij : (i + j : ZMod n) = (((i.val : ℤ) + (j.val : ℤ) : ℤ) : ZMod n) := by
          simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [hij, zpow_zmod_val_eq_zpow hRn, zpow_add]
      | sr j =>
        change R ^ (j - i).val = (S * R ^ i.val) * (S * R ^ j.val)
        have hstep : (S * R ^ i.val) * (S * R ^ j.val) =
            (S * S) * ((R ^ (i.val : ℤ))⁻¹ * R ^ (j.val : ℤ)) := by
          calc
            (S * R ^ i.val) * (S * R ^ j.val) = S * (R ^ i.val * S) * R ^ j.val := by group
            _ = S * (S * (R ^ (i.val : ℤ))⁻¹) * R ^ (j.val : ℤ) := by
              rw [conj_involution_pow hS2 hSR i.val, hzpow]
            _ = (S * S) * ((R ^ (i.val : ℤ))⁻¹ * R ^ (j.val : ℤ)) := by group
        have hji : (j - i : ZMod n) = (((j.val : ℤ) - (i.val : ℤ) : ℤ) : ZMod n) := by
          simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [hstep, hS2, one_mul, hzpow, hji, zpow_zmod_val_eq_zpow hRn, sub_eq_neg_add, zpow_add,
          zpow_neg]

@[scoped simp] theorem dihedralLift_r {n : ℕ} [NeZero n] {H : Type*} [Group H] (R S : H)
    (hRn : R ^ n = 1) (hS2 : S * S = 1) (hSR : S * R = R⁻¹ * S) (i : ZMod n) :
    dihedralLift R S hRn hS2 hSR (DihedralGroup.r i) = R ^ i.val := rfl

@[scoped simp] theorem dihedralLift_sr {n : ℕ} [NeZero n] {H : Type*} [Group H] (R S : H)
    (hRn : R ^ n = 1) (hS2 : S * S = 1) (hSR : S * R = R⁻¹ * S) (i : ZMod n) :
    dihedralLift R S hRn hS2 hSR (DihedralGroup.sr i) = S * R ^ i.val := rfl

private lemma fin_two_mat_mul {R : Type*} [NonUnitalNonAssocSemiring R] (a b c d a' b' c' d' : R) :
    Matrix.of ![![a, b], ![c, d]] * Matrix.of ![![a', b'], ![c', d']] =
      Matrix.of ![![a * a' + b * c', a * b' + b * d'], ![c * a' + d * c', c * b' + d * d']] :=
  matrix_fin_two_ext (mul_apply_fin_two _ _ 0 0) (mul_apply_fin_two _ _ 0 1)
    (mul_apply_fin_two _ _ 1 0) (mul_apply_fin_two _ _ 1 1)

private lemma fin_two_mat_eq_one {R : Type*} [Semiring R] :
    Matrix.of ![![(1 : R), 0], ![0, 1]] = (1 : Matrix (Fin 2) (Fin 2) R) :=
  matrix_fin_two_ext rfl (Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)).symm
    (Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)).symm rfl

private lemma fin_two_of_ext {R : Type*} {a b c d a' b' c' d' : R}
    (h00 : a = a') (h01 : b = b') (h10 : c = c') (h11 : d = d') :
    Matrix.of ![![a, b], ![c, d]] = Matrix.of ![![a', b'], ![c', d']] := by
  rw [h00, h01, h10, h11]

/-- Criterion for two explicit `2 × 2` matrices to multiply to the identity matrix `1`. -/
theorem matFinTwo_mul_eq_one {R : Type*} [Semiring R] {a b c d a' b' c' d' : R}
    (h00 : a * a' + b * c' = 1) (h01 : a * b' + b * d' = 0)
    (h10 : c * a' + d * c' = 0) (h11 : c * b' + d * d' = 1) :
    Matrix.of ![![a, b], ![c, d]] * Matrix.of ![![a', b'], ![c', d']] = 1 := by
  rw [fin_two_mat_mul, ← fin_two_mat_eq_one]
  exact fin_two_of_ext h00 h01 h10 h11

/-- Quarter-turn `2 × 2` rotation unit `![![0, -1], ![1, 0]]` over a commutative ring `K`. -/
def rotFourUnit (K : Type*) [CommRing K] : (Matrix (Fin 2) (Fin 2) K)ˣ where
  val := Matrix.of ![![0, -1], ![1, 0]]
  inv := Matrix.of ![![0, 1], ![-1, 0]]
  val_inv := matFinTwo_mul_eq_one (by ring) (by ring) (by ring) (by ring)
  inv_val := matFinTwo_mul_eq_one (by ring) (by ring) (by ring) (by ring)

/-- Coordinate-reflection `2 × 2` involution unit `![![1, 0], ![0, -1]]` over `K`. -/
def reflTwoUnit (K : Type*) [CommRing K] : (Matrix (Fin 2) (Fin 2) K)ˣ where
  val := Matrix.of ![![1, 0], ![0, -1]]
  inv := Matrix.of ![![1, 0], ![0, -1]]
  val_inv := matFinTwo_mul_eq_one (by ring) (by ring) (by ring) (by ring)
  inv_val := matFinTwo_mul_eq_one (by ring) (by ring) (by ring) (by ring)

/-- The quarter-turn unit `rotFourUnit K` has order dividing `4`. -/
theorem rotFourUnit_pow_four (K : Type*) [CommRing K] : rotFourUnit K ^ 4 = 1 := by
  have hsq : Units.val (rotFourUnit K * rotFourUnit K) = Matrix.of ![![-1, 0], ![0, -1]] := by
    rw [Units.val_mul]
    change Matrix.of ![![(0 : K), -1], ![1, 0]] * Matrix.of ![![0, -1], ![1, 0]] = _
    rw [fin_two_mat_mul]
    exact fin_two_of_ext (by ring) (by ring) (by ring) (by ring)
  have hpow : rotFourUnit K ^ 4 =
      (rotFourUnit K * rotFourUnit K) * (rotFourUnit K * rotFourUnit K) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [hpow]
  apply Units.ext
  rw [Units.val_mul, hsq, Units.val_one]
  exact matFinTwo_mul_eq_one (by ring) (by ring) (by ring) (by ring)

/-- The reflection unit `reflTwoUnit K` is an involution. -/
theorem reflTwoUnit_mul_self (K : Type*) [CommRing K] : reflTwoUnit K * reflTwoUnit K = 1 :=
  Units.ext (reflTwoUnit K).val_inv

/-- Dihedral inversion relation `S * R = R⁻¹ * S` between `reflTwoUnit K` and `rotFourUnit K`. -/
theorem reflTwoUnit_mul_rotFourUnit (K : Type*) [CommRing K] :
    reflTwoUnit K * rotFourUnit K = (rotFourUnit K)⁻¹ * reflTwoUnit K := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  change Matrix.of ![![(1 : K), 0], ![0, -1]] * Matrix.of ![![0, -1], ![1, 0]] =
    Matrix.of ![![0, 1], ![-1, 0]] * Matrix.of ![![1, 0], ![0, -1]]
  rw [fin_two_mat_mul, fin_two_mat_mul]
  exact fin_two_of_ext (by ring) (by ring) (by ring) (by ring)

/-- Standard `2 × 2` dihedral representation of `DihedralGroup 4` over `K`. -/
def dihedralFourGL (K : Type*) [CommRing K] : DihedralGroup 4 →* (Matrix (Fin 2) (Fin 2) K)ˣ :=
  dihedralLift (rotFourUnit K) (reflTwoUnit K)
    (rotFourUnit_pow_four K) (reflTwoUnit_mul_self K) (reflTwoUnit_mul_rotFourUnit K)

private lemma dihedralFourGL_r_one (K : Type*) [CommRing K] :
    dihedralFourGL K (DihedralGroup.r 1) = rotFourUnit K := pow_one (rotFourUnit K)

private lemma dihedralFourGL_sr_zero (K : Type*) [CommRing K] :
    dihedralFourGL K (DihedralGroup.sr 0) = reflTwoUnit K := by
  simp only [dihedralFourGL, dihedralLift_sr, ZMod.val_zero, pow_zero, mul_one]

/-- The trace of `dihedralFourGL K` on the rotation generator `r 1` vanishes. -/
theorem trace_dihedralFourGL_r_one (K : Type*) [CommRing K] :
    Matrix.trace (dihedralFourGL K (DihedralGroup.r 1) : Matrix (Fin 2) (Fin 2) K) = 0 := by
  rw [dihedralFourGL_r_one, Matrix.trace_fin_two]
  simp only [rotFourUnit, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]

/-- The determinant of `dihedralFourGL K` on the rotation generator `r 1` equals `1`. -/
theorem det_dihedralFourGL_r_one (K : Type*) [CommRing K] :
    Matrix.det (dihedralFourGL K (DihedralGroup.r 1) : Matrix (Fin 2) (Fin 2) K) = 1 := by
  rw [dihedralFourGL_r_one, Matrix.det_fin_two]
  simp only [rotFourUnit, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The determinant of `dihedralFourGL K` on the reflection `sr 0` equals `-1`. -/
theorem det_dihedralFourGL_sr_zero (K : Type*) [CommRing K] :
    Matrix.det (dihedralFourGL K (DihedralGroup.sr 0) : Matrix (Fin 2) (Fin 2) K) = -1 := by
  rw [dihedralFourGL_sr_zero, Matrix.det_fin_two]
  simp only [reflTwoUnit, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Concrete non-abelian `IrreducibleTwoRep` of `DihedralGroup 4` away from characteristic `2`. -/
def dihedralFourIrred (K : Type*) [Field K] [NeZero (2 : K)] :
    IrreducibleTwoRep (DihedralGroup 4) K where
  rep := dihedralFourGL K
  centralizer_eq_scalars M hM := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    have hcomm_refl := hM (DihedralGroup.sr 0)
    rw [dihedralFourGL_sr_zero] at hcomm_refl
    have h01 : M 0 1 = 0 := by
      have he := congr_fun (congr_fun hcomm_refl 0) 1
      rw [mul_apply_fin_two, mul_apply_fin_two] at he
      simp only [reflTwoUnit, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at he
      have h2m : (2 : K) * M 0 1 = 0 := by
        calc
          (2 : K) * M 0 1 = (1 * M 0 1 + 0 * M 1 1) - (M 0 0 * 0 + M 0 1 * (-1)) := by ring
          _ = 0 := sub_eq_zero.mpr he.symm
      exact (mul_eq_zero.mp h2m).resolve_left h2
    have h10 : M 1 0 = 0 := by
      have he := congr_fun (congr_fun hcomm_refl 1) 0
      rw [mul_apply_fin_two, mul_apply_fin_two] at he
      simp only [reflTwoUnit, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at he
      have h2m : (2 : K) * M 1 0 = 0 := by
        calc
          (2 : K) * M 1 0 = (M 1 0 * 1 + M 1 1 * 0) - (0 * M 0 0 + (-1) * M 1 0) := by ring
          _ = 0 := sub_eq_zero.mpr he
      exact (mul_eq_zero.mp h2m).resolve_left h2
    have hcomm_rot := hM (DihedralGroup.r 1)
    rw [dihedralFourGL_r_one] at hcomm_rot
    have hdiag : M 1 1 = M 0 0 := by
      have he := congr_fun (congr_fun hcomm_rot 0) 1
      rw [mul_apply_fin_two, mul_apply_fin_two] at he
      simp only [rotFourUnit, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at he
      calc
        M 1 1 = -(0 * M 0 1 + (-1) * M 1 1) := by ring
        _ = -(M 0 0 * (-1) + M 0 1 * 0) := by rw [he]
        _ = M 0 0 := by ring
    exact ⟨M 0 0, matrix_fin_two_eq_scalar M (M 0 0) rfl h01 h10 hdiag⟩

/-- Upper elementary `2 × 2` transvection unit `![![1, 1], ![0, 1]]`. -/
def transvectionUpperUnit (K : Type*) [CommRing K] : (Matrix (Fin 2) (Fin 2) K)ˣ where
  val := Matrix.of ![![1, 1], ![0, 1]]
  inv := Matrix.of ![![1, -1], ![0, 1]]
  val_inv := matFinTwo_mul_eq_one (by ring) (by ring) (by ring) (by ring)
  inv_val := matFinTwo_mul_eq_one (by ring) (by ring) (by ring) (by ring)

/-- Lower elementary `2 × 2` transvection unit `![![1, 0], ![1, 1]]`. -/
def transvectionLowerUnit (K : Type*) [CommRing K] : (Matrix (Fin 2) (Fin 2) K)ˣ where
  val := Matrix.of ![![1, 0], ![1, 1]]
  inv := Matrix.of ![![1, 0], ![-1, 1]]
  val_inv := matFinTwo_mul_eq_one (by ring) (by ring) (by ring) (by ring)
  inv_val := matFinTwo_mul_eq_one (by ring) (by ring) (by ring) (by ring)

/-- Tautological non-abelian `IrreducibleTwoRep` of `(Matrix (Fin 2) (Fin 2) K)ˣ` over any field. -/
def fullGLTwoIrred (K : Type*) [Field K] : IrreducibleTwoRep (Matrix (Fin 2) (Fin 2) K)ˣ K where
  rep := MonoidHom.id (Matrix (Fin 2) (Fin 2) K)ˣ
  centralizer_eq_scalars M hM := by
    have hU := hM (transvectionUpperUnit K)
    have hL := hM (transvectionLowerUnit K)
    have h10 : M 1 0 = 0 := by
      have he := congr_fun (congr_fun hU 0) 0
      rw [MonoidHom.id_apply, mul_apply_fin_two, mul_apply_fin_two] at he
      simp only [transvectionUpperUnit, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at he
      calc
        M 1 0 = (1 * M 0 0 + 1 * M 1 0) - (M 0 0 * 1 + M 0 1 * 0) := by ring
        _ = 0 := sub_eq_zero.mpr he.symm
    have hdiag : M 1 1 = M 0 0 := by
      have he := congr_fun (congr_fun hU 0) 1
      rw [MonoidHom.id_apply, mul_apply_fin_two, mul_apply_fin_two] at he
      simp only [transvectionUpperUnit, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at he
      calc
        M 1 1 = (1 * M 0 1 + 1 * M 1 1) - M 0 1 := by ring
        _ = (M 0 0 * 1 + M 0 1 * 1) - M 0 1 := by rw [← he]
        _ = M 0 0 := by ring
    have h01 : M 0 1 = 0 := by
      have he := congr_fun (congr_fun hL 0) 0
      rw [MonoidHom.id_apply, mul_apply_fin_two, mul_apply_fin_two] at he
      simp only [transvectionLowerUnit, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at he
      calc
        M 0 1 = (M 0 0 * 1 + M 0 1 * 1) - (1 * M 0 0 + 0 * M 1 0) := by ring
        _ = 0 := sub_eq_zero.mpr he
    exact ⟨M 0 0, matrix_fin_two_eq_scalar M (M 0 0) rfl h01 h10 hdiag⟩

@[scoped simp] theorem fullGLTwoIrred_rep (K : Type*) [Field K] :
    (fullGLTwoIrred K).rep = MonoidHom.id (Matrix (Fin 2) (Fin 2) K)ˣ := rfl

end ConcreteIrreducibleTwoProducers

/-! ### 6. Sharpness Counterexamples: Non-Semisimplicity and Positive Characteristic -/

section SharpnessCounterexamples

/-- Unipotent `2 × 2` shear representation `g ↦ ![![1, Int.cast (toAdd g)], ![0, 1]]` over `ℚ`. -/
def unipotentShearRep : Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  toFun g :=
    { val := Matrix.of ![![1, Int.cast (Multiplicative.toAdd g)], ![0, 1]]
      inv := Matrix.of ![![1, -Int.cast (Multiplicative.toAdd g)], ![0, 1]]
      val_inv := matFinTwo_mul_eq_one (by ring) (by ring) (by ring) (by ring)
      inv_val := matFinTwo_mul_eq_one (by ring) (by ring) (by ring) (by ring) }
  map_one' := Units.ext (by
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · simp only [Fin.zero_eta, Fin.mk_one, toAdd_one, Int.cast_zero, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    · fin_cases j
      · simp only [Fin.mk_one, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Units.val_one, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      · rfl)
  map_mul' g h := Units.ext (by
    ext i j
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i
    · fin_cases j
      · simp only [Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, toAdd_mul, Int.cast_add]
        ring
    · fin_cases j
      · simp only [Fin.mk_one, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
      · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring)

/-- Every element in the image of `unipotentShearRep` has trace `2`. -/
theorem trace_unipotentShearRep (g : Multiplicative ℤ) :
    Matrix.trace (unipotentShearRep g : Matrix (Fin 2) (Fin 2) ℚ) = 2 := by
  rw [Matrix.trace_fin_two]
  simp only [unipotentShearRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Every element in the image of `unipotentShearRep` has determinant `1`. -/
theorem det_unipotentShearRep (g : Multiplicative ℤ) :
    Matrix.det (unipotentShearRep g : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
  rw [Matrix.det_fin_two]
  simp only [unipotentShearRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Every element in the image of `unipotentShearRep` has characteristic polynomial `(X - 1)^2`. -/
theorem charpoly_unipotentShearRep (g : Multiplicative ℤ) :
    Matrix.charpoly (unipotentShearRep g : Matrix (Fin 2) (Fin 2) ℚ) = (Polynomial.X - 1) ^ 2 := by
  rw [Matrix.charpoly_fin_two, trace_unipotentShearRep, det_unipotentShearRep, map_one,
    map_ofNat Polynomial.C 2]
  ring

/-- Semisimplification sharpness: `unipotentShearRep` and the trivial `2`-dimensional lift share
equal traces and characteristic polynomials everywhere on `Multiplicative ℤ`, yet are not
`GL_2(ℚ)`-conjugate. -/
theorem unipotent_shear_same_trace_not_conjugate :
    (∀ g : Multiplicative ℤ, Matrix.trace (unipotentShearRep g : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.trace ((trivialSplitLift 2 (Multiplicative ℤ) ℚ).toGLRep g :
        Matrix (Fin 2) (Fin 2) ℚ)) ∧
    (∀ g : Multiplicative ℤ, Matrix.charpoly (unipotentShearRep g : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.charpoly ((trivialSplitLift 2 (Multiplicative ℤ) ℚ).toGLRep g :
        Matrix (Fin 2) (Fin 2) ℚ)) ∧
    ¬ IsGLConjugate (trivialSplitLift 2 (Multiplicative ℤ) ℚ).toGLRep unipotentShearRep := by
  refine ⟨?_, fun g ↦ by rw [charpoly_unipotentShearRep, charpoly_trivialSplitLift], ?_⟩
  · intro g
    rw [trace_unipotentShearRep, trace_trivialSplitLift]
    norm_num
  · rintro ⟨P, hP⟩
    have hg := hP (Multiplicative.ofAdd 1)
    rw [trivialSplitLift_toGLRep_apply, mul_one, mul_inv_cancel] at hg
    have h01 := congr_fun (congr_fun
      (congr_arg (Units.val (α := Matrix (Fin 2) (Fin 2) ℚ)) hg) 0) 1
    simp only [Units.val_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      unipotentShearRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, toAdd_ofAdd, Int.cast_one] at h01
    exact zero_ne_one h01

/-- `unipotentShearRep` is not `GL_2(ℚ)`-conjugate to any `SplitSemisimpleLift` over `ℚ`. -/
theorem unipotentShearRep_not_isGLConjugate_splitSemisimpleLift
    (L : SplitSemisimpleLift 2 (Multiplicative ℤ) ℚ) :
    ¬ IsGLConjugate unipotentShearRep L.toGLRep := by
  intro hconj
  have htriv : IsGLConjugate L.toGLRep (trivialSplitLift 2 (Multiplicative ℤ) ℚ).toGLRep := by
    rw [SplitSemisimpleLift.conjugate_iff_trace_eq]
    intro g
    rw [← hconj.trace_eq g, unipotent_shear_same_trace_not_conjugate.1 g]
  exact unipotent_shear_same_trace_not_conjugate.2.2 (hconj.trans htriv).symm

/-- General positive-characteristic trace collision: over `[Field K] [CharP K p]`, `p` copies of
`χ₁` and `p` copies of `χ₂ ≠ χ₁` have identical trace `0` yet distinct character multisets. -/
theorem char_p_sum_trace_collision_of_charP {p : ℕ} [NeZero p] {G K : Type*}
    [Group G] [Field K] [CharP K p] {χ₁ χ₂ : G →* Kˣ} (hdistinct : χ₁ ≠ χ₂) :
    let L₁ : SplitSemisimpleLift p G K := ⟨fun _ ↦ χ₁⟩
    let L₂ : SplitSemisimpleLift p G K := ⟨fun _ ↦ χ₂⟩
    (∀ g : G, Matrix.trace (L₁.toGLRep g : Matrix (Fin p) (Fin p) K) = 0 ∧
      Matrix.trace (L₂.toGLRep g : Matrix (Fin p) (Fin p) K) = 0) ∧
    Multiset.map L₁.chars Finset.univ.val ≠ Multiset.map L₂.chars Finset.univ.val := by
  dsimp only
  refine ⟨fun g ↦ ?_, fun hmul ↦ ?_⟩
  · rw [SplitSemisimpleLift.trace_toGLRep, SplitSemisimpleLift.trace_toGLRep]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      CharP.cast_eq_zero, zero_mul, and_self]
  · rcases (multiset_map_univ_eq_iff_exists_perm
      (fun _ : Fin p ↦ χ₁) (fun _ : Fin p ↦ χ₂)).mp hmul with ⟨_, hperm⟩
    exact hdistinct (hperm ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩)

/-- Concrete positive-characteristic counterexample over `ZMod 3` on `G = (ZMod 3)ˣ`. -/
theorem char_p_sum_trace_collision :
    let L₁ : SplitSemisimpleLift 3 (ZMod 3)ˣ (ZMod 3) := ⟨fun _ ↦ 1⟩
    let L₂ : SplitSemisimpleLift 3 (ZMod 3)ˣ (ZMod 3) := ⟨fun _ ↦ MonoidHom.id (ZMod 3)ˣ⟩
    (∀ u : (ZMod 3)ˣ, Matrix.trace (L₁.toGLRep u : Matrix (Fin 3) (Fin 3) (ZMod 3)) =
      Matrix.trace (L₂.toGLRep u : Matrix (Fin 3) (Fin 3) (ZMod 3))) ∧
    Multiset.map L₁.chars Finset.univ.val ≠ Multiset.map L₂.chars Finset.univ.val ∧
    ¬ IsGLConjugate L₁.toGLRep L₂.toGLRep := by
  dsimp only
  let u₀ : (ZMod 3)ˣ := { val := 2, inv := 2, val_inv := by decide, inv_val := by decide }
  have hdistinct : (1 : (ZMod 3)ˣ →* (ZMod 3)ˣ) ≠ MonoidHom.id (ZMod 3)ˣ := fun heq ↦ by
    have hu := congr_arg Units.val (DFunLike.congr_fun heq u₀)
    change (1 : ZMod 3) = 2 at hu
    revert hu
    decide
  have hgen := char_p_sum_trace_collision_of_charP (p := 3) hdistinct
  refine ⟨fun u ↦ by rw [(hgen.1 u).1, (hgen.1 u).2], hgen.2, ?_⟩
  rintro ⟨P, hP⟩
  have hu₀ := hP u₀
  have hL₁ : ({ chars := fun _ : Fin 3 ↦ (1 : (ZMod 3)ˣ →* (ZMod 3)ˣ) } :
      SplitSemisimpleLift 3 (ZMod 3)ˣ (ZMod 3)).toGLRep u₀ = 1 :=
    trivialSplitLift_toGLRep_apply 3 (ZMod 3)ˣ (ZMod 3) u₀
  rw [hL₁, mul_one, mul_inv_cancel] at hu₀
  have h00 := congr_fun (congr_fun
    (congr_arg (Units.val (α := Matrix (Fin 3) (Fin 3) (ZMod 3))) hu₀) 0) 0
  simp only [Units.val_one, Matrix.one_apply_eq, SplitSemisimpleLift.coe_toGLRep_apply,
    Matrix.diagonal_apply_eq, MonoidHom.id_apply] at h00
  change (1 : ZMod 3) = 2 at h00
  revert h00
  decide

/-- Characteristic-`2` sharpness for `dihedralFourIrred`: over `ZMod 2`, `![![0, 1], ![1, 0]]`
commutes with `dihedralFourGL (ZMod 2)` yet is not scalar. -/
theorem dihedralFourGL_char_two_nonscalar_commutant :
    let W : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![1, 0]]
    (∀ g : DihedralGroup 4, W * (dihedralFourGL (ZMod 2) g : Matrix (Fin 2) (Fin 2) (ZMod 2)) =
      (dihedralFourGL (ZMod 2) g : Matrix (Fin 2) (Fin 2) (ZMod 2)) * W) ∧
    ¬ ∃ c : ZMod 2, W = Matrix.scalar (Fin 2) c := by
  dsimp only
  let W : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![1, 0]]
  have hrefl_one : reflTwoUnit (ZMod 2) = 1 :=
    Units.ext (matrix_fin_two_ext (by decide) (by decide) (by decide) (by decide))
  have hrot_W : (rotFourUnit (ZMod 2) : Matrix (Fin 2) (Fin 2) (ZMod 2)) = W :=
    matrix_fin_two_ext (by decide) (by decide) (by decide) (by decide)
  have hpow_comm : ∀ k : ℕ,
      W * Units.val (rotFourUnit (ZMod 2) ^ k) = Units.val (rotFourUnit (ZMod 2) ^ k) * W := by
    intro k
    induction k with
    | zero => simp only [pow_zero, Units.val_one, Matrix.mul_one, Matrix.one_mul]
    | succ k ih => rw [pow_succ, Units.val_mul, hrot_W, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  refine ⟨fun g ↦ ?_, ?_⟩
  · cases g with
    | r i =>
      simp only [dihedralFourGL, dihedralLift_r]
      exact hpow_comm i.val
    | sr i =>
      simp only [dihedralFourGL, dihedralLift_sr, hrefl_one, one_mul]
      exact hpow_comm i.val
  · rintro ⟨c, hc⟩
    have h := congr_fun (congr_fun hc 0) 1
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hne, one_ne_zero] at h

end SharpnessCounterexamples

/-- Concrete rank-three trivial split semisimple matrix lift on `DihedralGroup 4` over `ℚ`. -/
def ratDihedralThreeTrivLift : SplitSemisimpleLift 3 (DihedralGroup 4) ℚ :=
  trivialSplitLift 3 (DihedralGroup 4) ℚ

/-- Concrete rank-two trivial split semisimple matrix lift on `Equiv.Perm (Fin 3)` over `ℚ`. -/
def ratPermThreeTwoTrivLift : SplitSemisimpleLift 2 (Equiv.Perm (Fin 3)) ℚ :=
  trivialSplitLift 2 (Equiv.Perm (Fin 3)) ℚ

/-- Concrete absolutely irreducible two-dimensional representation of `DihedralGroup 4` over `ℚ`. -/
def ratDihedralFourIrred : IrreducibleTwoRep (DihedralGroup 4) ℚ :=
  dihedralFourIrred ℚ

/-- Concrete tautological absolutely irreducible representation of `GL_2(ℚ)` over `ℚ`. -/
def ratFullGLTwoIrred : IrreducibleTwoRep (Matrix (Fin 2) (Fin 2) ℚ)ˣ ℚ :=
  fullGLTwoIrred ℚ

end GaloisRepresentations.SemisimpleMatrixLift

