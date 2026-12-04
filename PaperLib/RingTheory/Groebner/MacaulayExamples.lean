module

public import Mathlib.Data.Fin.Tuple.Basic
public import PaperLib.RingTheory.Groebner.MacaulayMinimal

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Macaulay Bases and Extension Degrees of Grids and Low-Weight Boolean Sets

This module computes explicit Macaulay bases, Macaulay complexities, and extension degrees for
univariate subsets `H ⊆ K`, Cartesian grids `H^m ⊆ K^m`, Boolean vectors of Hamming weight at most
`1` (`{0, 1}^n_{≤ 1}`), and their Cartesian powers `({0, 1}^a_{≤ 1})^c`. All results are proved over
arbitrary fields under standard Lean axioms.

## Main definitions

* `PaperLib.MvPolynomial.oneDimVanishingPoly`: `∏ h ∈ H, (X 0 - C h)`.
* `PaperLib.MvPolynomial.oneDimSet`, `PaperLib.MvPolynomial.cubeSet`: 1D subsets and grids `H^m`.
* `PaperLib.MvPolynomial.hammingWeightLeOneSet`, `PaperLib.MvPolynomial.hammingWeightLeOneProd`:
  Boolean vectors of Hamming weight at most `1` and their Cartesian powers.

## Main results

* `PaperLib.MvPolynomial.isMacaulayBasis_oneDim`, `PaperLib.MvPolynomial.macaulayComplexity_oneDim`,
  `PaperLib.MvPolynomial.extensionDegree_oneDim`: exact Macaulay complexity `1` and extension
  degree `|H| - 1` for finite `H ⊆ K`.
* `PaperLib.MvPolynomial.macaulayComplexity_cube_le`,
  `PaperLib.MvPolynomial.extensionDegree_cube_le`: complexity `≤ m` and extension degree
  `≤ m * (|H| - 1)` for `H^m`.
* `PaperLib.MvPolynomial.isMacaulayBasis_hammingWeightLeOne`,
  `PaperLib.MvPolynomial.macaulayComplexity_hammingWeightLeOne_le`,
  `PaperLib.MvPolynomial.extensionDegree_hammingWeightLeOne`: Macaulay basis of size `≤ n(n+1)/2`
  and extension degree `1` for `{0, 1}^n_{≤ 1}`.
* `PaperLib.MvPolynomial.macaulayComplexity_hammingWeightLeOneProd_le`,
  `PaperLib.MvPolynomial.extensionDegree_hammingWeightLeOneProd_le`: complexity
  `≤ c * (a * (a + 1) / 2)` and extension degree `≤ c` for `({0, 1}^a_{≤ 1})^c`.

## References

* F. S. Macaulay, *The Algebraic Theory of Modular Systems*, Cambridge Tracts in Mathematics and
  Mathematical Physics 19, Cambridge University Press, 1916.
* H. M. Möller and T. Sauer, "H-bases for polynomial interpolation and system solving",
  *Adv. Comput. Math.* 12 (2000), 335–362, doi:10.1023/A:1018975724961.
-/

public section

open MvPolynomial Finset
open scoped BigOperators

namespace PaperLib.MvPolynomial

/-! ### Standard textbook examples: 1D sets, cubes, and Hamming-weight-≤1 sets -/

section Examples

variable {K : Type*} [Field K]

private noncomputable def finOneEquiv :
    MvPolynomial (Fin 1) K ≃ₐ[K] Polynomial K :=
  AlgEquiv.ofAlgHom
    (aeval (fun _ : Fin 1 => Polynomial.X))
    (Polynomial.aeval (X (0 : Fin 1)))
    (by ext; simp)
    (by ext i; rw [Fin.eq_zero i]; simp)

/-- The univariate vanishing polynomial `∏ h ∈ H, (X 0 - C h)` in `MvPolynomial (Fin 1) K`. -/
noncomputable def oneDimVanishingPoly (H : Finset K) : MvPolynomial (Fin 1) K :=
  ∏ h ∈ H, (X 0 - C h)

@[simp]
theorem oneDimVanishingPoly_empty : oneDimVanishingPoly (∅ : Finset K) = 1 := by
  simp [oneDimVanishingPoly]

@[simp]
theorem eval_oneDimVanishingPoly (H : Finset K) (x : Fin 1 → K) :
    eval x (oneDimVanishingPoly H) = ∏ h ∈ H, (x 0 - h) := by
  simp [oneDimVanishingPoly]

/-- The 1D subset `{x : Fin 1 → K | x 0 ∈ H}`. -/
def oneDimSet (H : Finset K) : Set (Fin 1 → K) :=
  {x | x 0 ∈ H}

omit [Field K] in
@[simp]
theorem mem_oneDimSet_iff {H : Finset K} {x : Fin 1 → K} :
    x ∈ oneDimSet H ↔ x 0 ∈ H :=
  Iff.rfl

/-- The grid `H^m ⊆ (Fin m → K)`. -/
def cubeSet (m : ℕ) (H : Finset K) : Set (Fin m → K) :=
  {x | ∀ i, x i ∈ H}

omit [Field K] in
theorem mem_cubeSet_iff {m : ℕ} {H : Finset K} {x : Fin m → K} :
    x ∈ cubeSet m H ↔ ∀ i, x i ∈ H := by
  simp [cubeSet]

/-- For a univariate subset `H ⊆ K`, `{∏_{h ∈ H} (x - h)}` is a Macaulay basis of
`vanishingIdeal (oneDimSet H)`. -/
theorem isMacaulayBasis_oneDim (H : Finset K) :
    IsMacaulayBasis ({oneDimVanishingPoly H} : Set (MvPolynomial (Fin 1) K))
      (vanishingIdeal (oneDimSet H)) := by
  classical
  let e1 : MvPolynomial (Fin 1) K ≃ₐ[K] Polynomial K := finOneEquiv
  have he1_van : e1 (oneDimVanishingPoly H) = ∏ h ∈ H, (Polynomial.X - Polynomial.C h) := by
    simp [oneDimVanishingPoly, e1, finOneEquiv, map_prod, map_sub]
  have heval_e1 : ∀ (P : MvPolynomial (Fin 1) K) (x : K),
      eval (fun _ : Fin 1 => x) P = (e1 P).eval x := by
    intro P x
    induction P using MvPolynomial.induction_on with
    | C a => simp [e1, finOneEquiv]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p i ih => rw [Fin.eq_zero i]; simp [e1, finOneEquiv, ih]
  rw [← Finset.coe_singleton, isMacaulayBasis_coe_iff]
  refine ⟨?_, fun P hP => ?_⟩
  · intro g hg
    rw [Finset.mem_coe, Finset.mem_singleton] at hg
    subst hg
    rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
    intro x hx
    rw [oneDimVanishingPoly, map_prod]
    exact Finset.prod_eq_zero hx (by simp)
  · -- In `K[X]`, `∏_{h ∈ H} (X - h)` divides `e1 P`.
    have hdiv : (∏ h ∈ H, (Polynomial.X - Polynomial.C h)) ∣ e1 P := by
      refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_) (fun h hh => ?_)
      · exact Polynomial.pairwise_coprime_X_sub_C (fun _ _ h => h) hab
      · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        rw [← heval_e1]
        exact mem_vanishingIdeal_iff.mp hP (fun _ => h) hh
    obtain ⟨q, hq⟩ := hdiv
    refine ⟨fun _ => e1.symm q, ?_, ?_⟩
    · rw [Finset.sum_singleton]
      apply e1.injective
      rw [map_mul, e1.apply_symm_apply, he1_van, mul_comm, hq]
    · intro g hg
      rw [Finset.mem_singleton.mp hg]
      have heq : e1.symm q * oneDimVanishingPoly H = P := by
        apply e1.injective
        rw [map_mul, e1.apply_symm_apply, he1_van, mul_comm, hq]
      rw [heq]

theorem macaulayComplexity_oneDim (H : Finset K) :
    macaulayComplexity (oneDimSet H) = 1 := by
  have hle : macaulayComplexity (oneDimSet H) ≤ 1 := by
    have := macaulayComplexity_le_card (G := {oneDimVanishingPoly H})
      (by simpa using isMacaulayBasis_oneDim H)
    simpa using this
  have hge : 1 ≤ macaulayComplexity (oneDimSet H) := by
    have hne : oneDimVanishingPoly H ≠ 0 := by
      intro h0
      have he1 : ((finOneEquiv (K := K))) (oneDimVanishingPoly H) = 0 := by simp [h0]
      have hprod : (∏ h ∈ H, (Polynomial.X - Polynomial.C h)) = 0 := by
        simpa [oneDimVanishingPoly, finOneEquiv, map_prod, map_sub] using he1
      exact Finset.prod_ne_zero_iff.mpr (fun h _ => Polynomial.X_sub_C_ne_zero h) hprod
    have hmem : oneDimVanishingPoly H ∈ vanishingIdeal (oneDimSet H) :=
      (isMacaulayBasis_oneDim H).subset rfl
    refine le_macaulayComplexity ⟨{oneDimVanishingPoly H}, by simpa using isMacaulayBasis_oneDim H⟩
      fun G hG => ?_
    by_contra hlt
    have hG0 : G = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hG0
    obtain ⟨h, hsupp, hsum, _⟩ := (isMacaulayBasis_iff.mp hG).2.2 _ hmem
    have : h.support = ∅ := Finset.subset_empty.mp
      (fun g hg => Finset.mem_coe.mp (hsupp hg))
    rw [this, Finset.sum_empty] at hsum
    exact hne hsum
  omega

theorem extensionDegree_oneDim {H : Finset K} (hH : H.Nonempty) :
    extensionDegree (oneDimSet H) = H.card - 1 := by
  classical
  have hfin : (oneDimSet H).Finite := by
    have heq : oneDimSet H = (fun a : K => fun _ : Fin 1 => a) '' (H : Set K) := by
      ext x
      constructor
      · intro hx; exact ⟨x 0, hx, funext fun i => by rw [Fin.eq_zero i]⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    rw [heq]
    exact H.finite_toSet.image _
  have hcard : hfin.toFinset.card = H.card := by
    have heq : hfin.toFinset = H.image (fun a : K => fun _ : Fin 1 => a) := by
      ext x
      simp only [Set.Finite.mem_toFinset, oneDimSet, Set.mem_ofPred_eq, Finset.mem_image]
      constructor
      · intro hx; exact ⟨x 0, hx, funext fun i => by rw [Fin.eq_zero i]⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    rw [heq, Finset.card_image_of_injective _ (fun a b hab => congrFun hab 0)]
  have hle : extensionDegree (oneDimSet H) ≤ H.card - 1 := by
    rw [← hcard]
    exact extensionDegree_le (hasExtensionDegreeLE_of_finite hfin)
  have hge : H.card - 1 ≤ extensionDegree (oneDimSet H) := by
    refine le_extensionDegree (fun d' hd' hExt => ?_) (exists_hasExtensionDegreeLE_of_finite hfin)
    obtain ⟨h₀, hh₀⟩ := hH
    obtain ⟨P, hPdeg, hPext⟩ := hExt.exists_poly (fun v => if v.1 0 = h₀ then 1 else 0)
    let p : Polynomial K := (finOneEquiv (K := K)) P
    have heval_all : ∀ (Q : MvPolynomial (Fin 1) K) (x : K),
        ((finOneEquiv (K := K)) Q).eval x = eval (fun _ : Fin 1 => x) Q := by
      intro Q x
      induction Q using MvPolynomial.induction_on with
      | C a => simp [finOneEquiv]
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X p₁ i ih =>
        rw [Fin.eq_zero i, map_mul, Polynomial.eval_mul, map_mul, ih]
        simp [finOneEquiv]
    have hp_eval : ∀ x : K, p.eval x = eval (fun _ : Fin 1 => x) P := heval_all P
    have hp_ne : p ≠ 0 := by
      intro h0
      have := hPext ⟨fun _ => h₀, hh₀⟩
      have h1 : p.eval h₀ = 1 := by simpa [hp_eval] using this
      simp [h0] at h1
    have hp_deg : p.natDegree ≤ d' := by
      have h1 : p.natDegree ≤ P.totalDegree := by
        dsimp only [p]
        have hmap : ∀ (e : Fin 1 →₀ ℕ) (a : K),
            (finOneEquiv (K := K)) (monomial e a) = Polynomial.C a * Polynomial.X ^ (e 0) := by
          intro e a
          rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_one]
          simp [finOneEquiv]
        conv_lhs => rw [P.as_sum, map_sum]
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun e he => ?_⟩
        dsimp only [Function.comp_apply]
        rw [hmap]
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine (Polynomial.natDegree_X_pow_le (e 0)).trans ?_
        have hdeg : e 0 = e.degree := by
          change e 0 = e.sum (fun _ n => n)
          rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_one]
        rw [hdeg]
        exact totalDegree_monomial_le_of_mem_support he
      exact h1.trans hPdeg
    have hroots : H.erase h₀ ⊆ p.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot, hp_eval]
      have := hPext ⟨fun _ => x, (Finset.mem_erase.mp hx).2⟩
      simpa [(Finset.mem_erase.mp hx).1] using this
    have hrcard := (Finset.card_le_card hroots).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))
    rw [Finset.card_erase_of_mem hh₀] at hrcard
    omega
  omega

/-- Macaulay complexity of the `m`-dimensional grid `H^m` is at most `m`. -/
theorem macaulayComplexity_cube_le (m : ℕ) (H : Finset K) :
    macaulayComplexity (cubeSet m H) ≤ m := by
  classical
  induction m with
  | zero =>
    -- Every `x : Fin 0 → K` is unique (`Fin.elim0`), so `vanishingIdeal (cubeSet 0 H) = ⊥`.
    have hbot : vanishingIdeal (cubeSet 0 H) = ⊥ := by
      ext P
      simp only [mem_vanishingIdeal_iff, Ideal.mem_bot]
      constructor
      · intro hP
        have h0 := hP Fin.elim0 (fun i => i.elim0)
        ext e
        have he : e = 0 := by ext i; exact i.elim0
        subst he
        have hPe : eval Fin.elim0 P = P.coeff 0 := by
          rw [eval_eq']
          rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hb; exact (hb (by ext i; exact i.elim0)).elim
          · intro h0'; simp [Finsupp.notMem_support_iff.mp h0']
        simpa [hPe] using h0
      · rintro rfl; simp
    have hmac : IsMacaulayBasis ((∅ : Finset (MvPolynomial (Fin 0) K)) : Set _)
        (vanishingIdeal (cubeSet 0 H)) := by
      rw [hbot, isMacaulayBasis_coe_iff]
      refine ⟨by simp, fun P hP => ⟨0, by simp [Ideal.mem_bot.mp hP], by simp⟩⟩
    simpa using macaulayComplexity_le_card hmac
  | succ m ih =>
    -- Identify `Fin (m + 1)` with `Fin m ⊕ Fin 1`.
    let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
    have hpre : cubeSet (m + 1) H =
        (fun x : Fin (m + 1) → K => x ∘ e) ⁻¹' prodSet (cubeSet m H) (oneDimSet H) := by
      ext x
      simp only [cubeSet, Set.mem_preimage, mem_prodSet_iff, oneDimSet, Set.mem_ofPred_eq,
        Function.comp_apply]
      constructor
      · intro hx
        exact ⟨fun i => hx _, hx _⟩
      · rintro ⟨h1, h2⟩ i
        rcases e.surjective i with ⟨j | j, rfl⟩
        · exact h1 j
        · rw [Fin.eq_zero j]; exact h2
    have hfin_cube : (cubeSet m H).Finite := by
      have hsub : cubeSet m H ⊆ Set.pi Set.univ (fun _ : Fin m => (H : Set K)) :=
        fun x hx i _ => hx i
      exact (Set.Finite.pi fun _ => H.finite_toSet).subset hsub
    have hfin_one : (oneDimSet H).Finite := by
      have hsub : oneDimSet H ⊆ Set.pi Set.univ (fun _ : Fin 1 => (H : Set K)) :=
        fun x hx i _ => by rw [Fin.eq_zero i]; exact hx
      exact (Set.Finite.pi fun _ => H.finite_toSet).subset hsub
    obtain ⟨G, hGcard, hGmac, _⟩ := exists_minimal_macaulayBasis_degree_le
      (prodSet_finite hfin_cube hfin_one)
    let G' : Finset (MvPolynomial (Fin (m + 1)) K) := G.image (rename e)
    have hG'mac : IsMacaulayBasis (G' : Set _) (vanishingIdeal (cubeSet (m + 1) H)) := by
      rw [hpre]
      simpa [G', Finset.coe_image] using isMacaulayBasis_renameEquiv e hGmac
    calc macaulayComplexity (cubeSet (m + 1) H)
        ≤ G'.card := macaulayComplexity_le_card hG'mac
      _ ≤ G.card := Finset.card_image_le
      _ = macaulayComplexity (prodSet (cubeSet m H) (oneDimSet H)) := hGcard
      _ ≤ macaulayComplexity (cubeSet m H) + macaulayComplexity (oneDimSet H) :=
          macaulayComplexity_prod_le hfin_cube hfin_one
      _ ≤ m + 1 := by rw [macaulayComplexity_oneDim]; omega

/-- Extension degree of the `m`-dimensional grid `H^m` is at most `m * (|H| - 1)`. -/
theorem extensionDegree_cube_le (m : ℕ) {H : Finset K} (hH : H.Nonempty) :
    extensionDegree (cubeSet m H) ≤ m * (H.card - 1) := by
  classical
  induction m with
  | zero =>
    simp only [zero_mul]
    refine extensionDegree_le (hasExtensionDegreeLE_iff.mpr fun f =>
      ⟨C (f ⟨Fin.elim0, fun i => i.elim0⟩), by simp, fun v => ?_⟩)
    have hv : v = ⟨Fin.elim0, fun i => i.elim0⟩ := Subtype.ext (funext fun i => i.elim0)
    simp [hv]
  | succ m ih =>
    let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
    have hpre : cubeSet (m + 1) H =
        (fun x : Fin (m + 1) → K => x ∘ e) ⁻¹' prodSet (cubeSet m H) (oneDimSet H) := by
      ext x
      simp only [cubeSet, Set.mem_preimage, mem_prodSet_iff, oneDimSet, Set.mem_ofPred_eq,
        Function.comp_apply]
      constructor
      · intro hx; exact ⟨fun i => hx _, hx _⟩
      · rintro ⟨h1, h2⟩ i
        rcases e.surjective i with ⟨j | j, rfl⟩
        · exact h1 j
        · rw [Fin.eq_zero j]; exact h2
    have hfin_cube : (cubeSet m H).Finite :=
      (Set.Finite.pi fun _ => H.finite_toSet).subset fun x hx i _ => hx i
    have hfin_one : (oneDimSet H).Finite :=
      (Set.Finite.pi fun _ => H.finite_toSet).subset fun x hx i _ => by rw [Fin.eq_zero i]; exact hx
    have hprod := extensionDegree_prod_le hfin_cube hfin_one
    have hext_prod := hasExtensionDegreeLE_extensionDegree
      (exists_hasExtensionDegreeLE_of_finite (prodSet_finite hfin_cube hfin_one))
    rw [hpre]
    refine (extensionDegree_le (hasExtensionDegreeLE_reindex e hext_prod)).trans ?_
    refine hprod.trans ?_
    rw [extensionDegree_oneDim hH, Nat.succ_mul]
    exact Nat.add_le_add_right ih _

end Examples

section HammingWeightDefs

/-- The Boolean Hamming-weight-at-most-`1` subset `{0, 1}^n_{≤ 1} ⊆ (Fin n → K)`. -/
def hammingWeightLeOneSet (K : Type*) [Zero K] [One K] [Mul K] (n : ℕ) : Set (Fin n → K) :=
  {x | (∀ i, x i = 0 ∨ x i = 1) ∧ ∀ i j, i ≠ j → x i * x j = 0}

theorem mem_hammingWeightLeOneSet_iff {K : Type*} [Zero K] [One K] [Mul K]
    {n : ℕ} {x : Fin n → K} :
    x ∈ hammingWeightLeOneSet K n ↔
      (∀ i, x i = 0 ∨ x i = 1) ∧ ∀ i j, i ≠ j → x i * x j = 0 :=
  Iff.rfl

theorem hammingWeightLeOneSet_finite (K : Type*) [Field K] (n : ℕ) :
    (hammingWeightLeOneSet K n).Finite := by
  classical
  have hsub : hammingWeightLeOneSet K n ⊆
      Set.pi Set.univ (fun _ : Fin n => ({(0 : K), 1} : Set K)) := by
    intro x hx i _
    exact hx.1 i
  exact (Set.Finite.pi fun _ => Set.toFinite _).subset hsub

/-- The canonical quadratic Macaulay basis of `{0, 1}^n_{≤ 1}`:
`{X i ^ 2 - X i | i : Fin n} ∪ {X i * X j | i < j}`. -/
noncomputable def hammingWeightLeOneGenerators (K : Type*) [CommRing K] (n : ℕ) :
    Finset (MvPolynomial (Fin n) K) := by
  classical
  exact (Finset.univ.image fun i : Fin n => X i ^ 2 - X i) ∪
    ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).image fun p => X p.1 * X p.2)

end HammingWeightDefs

section Examples

variable {K : Type*} [Field K]

theorem card_hammingWeightLeOneGenerators_le (n : ℕ) :
    (hammingWeightLeOneGenerators K n).card ≤ n * (n + 1) / 2 := by
  classical
  unfold hammingWeightLeOneGenerators
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : (Finset.univ.image fun i : Fin n => (X i ^ 2 - X i : MvPolynomial (Fin n) K)).card ≤
      n := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => (X i ^ 2 - X i : MvPolynomial (Fin n) K))
  have h2 : ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).image
      fun p => (X p.1 * X p.2 : MvPolynomial (Fin n) K)).card ≤ n * (n - 1) / 2 := by
    refine Finset.card_image_le.trans ?_
    have hcard : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card = n.choose 2 := by
      have hbi : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card =
          ∑ i : Fin n, i.1 := by
        rw [Finset.card_filter, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.card_filter]
        have hfilt : (Finset.univ.filter fun i : Fin n => i < j) =
            (Finset.range j.1).attach.map
              ⟨fun k => ⟨k.1, (Finset.mem_range.mp k.2).trans j.2⟩,
               fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.lt_def]
          constructor
          · intro hij
            exact ⟨⟨i.1, Finset.mem_range.mpr hij⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
          · rintro ⟨⟨k, hk⟩, _, heq⟩
            rw [← heq]
            exact Finset.mem_range.mp hk
        rw [hfilt, Finset.card_map, Finset.card_attach, Finset.card_range]
      rw [hbi, Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id, Nat.choose_two_right]
    rw [hcard, Nat.choose_two_right]
  have hsum : n + n * (n - 1) / 2 = n * (n + 1) / 2 := by
    cases n with
    | zero => simp
    | succ m =>
      have h1 : (m + 1) * (m + 2) = 2 * (m + 1) + (m + 1) * m := by ring
      rw [Nat.add_sub_cancel, h1, Nat.mul_add_div (by omega : 0 < 2)]
  omega

/-- The quadratic polynomials `{X i ^ 2 - X i}` and `{X i * X j | i < j}` form a Macaulay basis
of `vanishingIdeal (hammingWeightLeOneSet K n)`. -/
theorem isMacaulayBasis_hammingWeightLeOne (n : ℕ) :
    IsMacaulayBasis (hammingWeightLeOneGenerators K n : Set (MvPolynomial (Fin n) K))
      (vanishingIdeal (hammingWeightLeOneSet K n)) := by
  classical
  let G := hammingWeightLeOneGenerators K n
  have hGI : (G : Set (MvPolynomial (Fin n) K)) ⊆ vanishingIdeal (hammingWeightLeOneSet K n) := by
    intro g hg
    rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
    intro x hx
    rw [Finset.mem_coe] at hg
    dsimp only [G] at hg
    unfold hammingWeightLeOneGenerators at hg
    rcases Finset.mem_union.mp hg with h1 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      rcases hx.1 i with hi | hi <;> simp [hi]
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h2
      have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
      simpa using hx.2 p.1 p.2 hne
  -- Reduce every monomial `e` modulo `G` to a linear polynomial `ℓ` (degree ≤ 1).
  have hmon : ∀ d (e : Fin n →₀ ℕ), e.degree ≤ d →
      ∃ (ℓ : MvPolynomial (Fin n) K) (h : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K),
        ℓ.totalDegree ≤ 1 ∧
        monomial e (1 : K) = ℓ + ∑ g ∈ G, h g * g ∧
        ∀ g ∈ G, (h g * g).totalDegree ≤ e.degree := by
    intro d
    induction d with
    | zero =>
      intro e he
      refine ⟨monomial e 1, fun _ => 0, (totalDegree_monomial_le e 1).trans (by omega),
        by simp, by simp⟩
    | succ d ih =>
      intro e he
      by_cases hle1 : e.degree ≤ 1
      · exact ⟨monomial e 1, fun _ => 0, (totalDegree_monomial_le e 1).trans hle1,
          by simp, by simp⟩
      · -- Since `e.degree ≥ 2`, either some coordinate has `e i ≥ 2` or two distinct `i < j`
        -- are both in `e.support`.
        by_cases hsq : ∃ i : Fin n, 2 ≤ e i
        · obtain ⟨i, hi⟩ := hsq
          let e' : Fin n →₀ ℕ := e - Finsupp.single i 2
          let e₁ : Fin n →₀ ℕ := e' + Finsupp.single i 1
          have he_eq : e = e' + Finsupp.single i 2 := by
            ext k
            by_cases hk : k = i
            · subst hk; simp [e']; omega
            · simp [e', hk]
          have he₁_deg : e₁.degree + 1 = e.degree := by
            have h2 : (Finsupp.single i 2).degree = 2 := by
              change (Finsupp.single i 2).sum (fun _ k => k) = 2; simp
            have h1 : (Finsupp.single i 1).degree = 1 := by
              change (Finsupp.single i 1).sum (fun _ k => k) = 1; simp
            have := congrArg Finsupp.degree he_eq
            rw [map_add, h2] at this
            have h1' : e₁.degree = e'.degree + 1 := by
              dsimp only [e₁]; rw [map_add, h1]
            omega
          obtain ⟨ℓ, h', hℓdeg, h'sum, h'deg⟩ := ih e₁ (by omega)
          let g₀ : MvPolynomial (Fin n) K := X i ^ 2 - X i
          have hg₀ : g₀ ∈ G := Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
          have hstep : monomial e (1 : K) = monomial e' 1 * g₀ + monomial e₁ 1 := by
            have h1 : monomial e' (1 : K) * X i ^ 2 = monomial e 1 := by
              rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, ← he_eq]
            have h2 : monomial e' (1 : K) * X i = monomial e₁ 1 := by
              rw [X, monomial_mul_monomial, one_mul]
            simp only [g₀, mul_sub, h1, h2]
            ring
          refine ⟨ℓ, fun g => h' g + (if g = g₀ then monomial e' 1 else 0), hℓdeg, ?_, ?_⟩
          · simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
              hg₀, ite_true]
            rw [hstep, h'sum]; ring
          · intro g hg
            rw [add_mul]
            refine (totalDegree_add _ _).trans (max_le ((h'deg g hg).trans (by omega)) ?_)
            by_cases hgg : g = g₀
            · subst hgg
              simp only [ite_true]
              rw [show monomial e' (1 : K) * g₀ = monomial e 1 - monomial e₁ 1 from
                eq_sub_of_add_eq hstep.symm]
              exact (totalDegree_sub _ _).trans
                (max_le (totalDegree_monomial_le e 1)
                  ((totalDegree_monomial_le e₁ 1).trans (by omega)))
            · simp [hgg]
        · push Not at hsq
          have hcard2 : 2 ≤ e.support.card := by
            have hsum : e.degree ≤ e.support.card := by
              change (∑ i ∈ e.support, e i) ≤ e.support.card
              calc ∑ i ∈ e.support, e i ≤ ∑ _i ∈ e.support, 1 :=
                    Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (hsq i)
                _ = e.support.card := by simp
            omega
          obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < e.support.card)
          wlog hlt : i < j generalizing i j
          · exact this j hj i hi hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
          let e' : Fin n →₀ ℕ := e - Finsupp.single i 1 - Finsupp.single j 1
          have hi1 : 1 ≤ e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          have hj1 : 1 ≤ e j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
          have he_eq : e = e' + Finsupp.single i 1 + Finsupp.single j 1 := by
            ext k
            by_cases hki : k = i
            · subst hki; simp [e', hij]; omega
            · by_cases hkj : k = j
              · subst hkj; simp [e', hij.symm]; omega
              · simp [e', hki, hkj]
          let g₀ : MvPolynomial (Fin n) K := X i * X j
          have hg₀ : g₀ ∈ G := Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
          have hfac : monomial e (1 : K) = monomial e' 1 * g₀ := by
            dsimp only [g₀]
            rw [X, X, ← mul_assoc, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul,
              ← he_eq]
          refine ⟨0, fun g => if g = g₀ then monomial e' 1 else 0, by simp, ?_, ?_⟩
          · simp [ite_mul, Finset.sum_ite_eq', hg₀, hfac]
          · intro g _
            by_cases hgg : g = g₀
            · subst hgg
              simp only [ite_true, ← hfac]
              exact totalDegree_monomial_le e 1
            · simp [hgg]
  rw [isMacaulayBasis_coe_iff]
  refine ⟨hGI, fun P hP => ?_⟩
  choose ℓf hf hℓdeg hfsum hfdeg using fun e : Fin n →₀ ℕ => hmon e.degree e le_rfl
  let L : MvPolynomial (Fin n) K := ∑ e ∈ P.support, C (P.coeff e) * ℓf e
  let hP' : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K :=
    fun g => ∑ e ∈ P.support, C (P.coeff e) * hf e g
  have hPeq : P = L + ∑ g ∈ G, hP' g * g := by
    calc P = ∑ e ∈ P.support, C (P.coeff e) * monomial e 1 := by
            conv_lhs => rw [P.as_sum]
            refine Finset.sum_congr rfl fun e _ => by rw [C_mul_monomial, mul_one]
      _ = ∑ e ∈ P.support, C (P.coeff e) * (ℓf e + ∑ g ∈ G, hf e g * g) :=
            Finset.sum_congr rfl fun e _ => by rw [hfsum e]
      _ = L + ∑ g ∈ G, hP' g * g := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ => by
              simp only [hP', Finset.sum_mul, mul_assoc]
  have hLdeg : L.totalDegree ≤ 1 := by
    refine (totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro e _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hℓdeg e)
  -- `L` has degree ≤ 1 and vanishes on `{0, 1}^n_{≤ 1}`, hence `L = 0`.
  have hLvan : ∀ x ∈ hammingWeightLeOneSet K n, eval x L = 0 := by
    intro x hx
    have hPv := mem_vanishingIdeal_iff.mp hP x hx
    have hGv : eval x (∑ g ∈ G, hP' g * g) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun g hg => by
        rw [map_mul, mem_vanishingIdeal_iff.mp (hGI (Finset.mem_coe.mpr hg)) x hx, mul_zero]
    have := congrArg (eval x) hPeq
    rw [hPv, map_add, hGv, add_zero] at this
    exact this.symm
  have hsingle_of_deg_le_one : ∀ {d : Fin n →₀ ℕ} {j : Fin n},
      d.degree ≤ 1 → j ∈ d.support → d = Finsupp.single j 1 := by
    intro d j hddeg hj
    have hj1 : 1 ≤ d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    have hle : d j ≤ d.degree :=
      Finset.single_le_sum (f := fun y => d y) (fun _ _ => Nat.zero_le _) hj
    ext k
    by_cases hkj : k = j
    · subst hkj; simp; omega
    · simp only [Finsupp.single_eq_of_ne hkj]
      by_contra hne0
      have hk : k ∈ d.support := Finsupp.mem_support_iff.mpr hne0
      have hsub : ({j, k} : Finset (Fin n)) ⊆ d.support := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact hj
        · rw [Finset.mem_singleton.mp ht']; exact hk
      have h2 : d j + d k ≤ d.degree := by
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun y => d y) hsub
          (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hkj)] at this
        exact this
      have : 1 ≤ d k := Nat.pos_of_ne_zero hne0
      omega
  have hLzero : L = 0 := by
    have hL0 : L.coeff 0 = 0 := by
      have h0mem : (0 : Fin n → K) ∈ hammingWeightLeOneSet K n := ⟨fun _ => Or.inl rfl, by simp⟩
      have hv := hLvan 0 h0mem
      have hev0 : eval (0 : Fin n → K) L = L.coeff 0 := by
        rw [eval_eq', Finset.sum_eq_single 0]
        · simp
        · intro d _ hd
          obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hd
          have hprod0 : (∏ k, (0 : K) ^ d k) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow (Finsupp.mem_support_iff.mp hj))
          simp [hprod0]
        · intro h0'; simp [Finsupp.notMem_support_iff.mp h0']
      exact hev0.symm.trans hv
    ext e
    by_cases he : e = 0
    · subst he; simpa using hL0
    · by_cases hdeg1 : e.degree ≤ 1
      · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr he
        have he_single : e = Finsupp.single i 1 := hsingle_of_deg_le_one hdeg1 hi
        subst he_single
        let ei : Fin n → K := Pi.single i 1
        have hei_mem : ei ∈ hammingWeightLeOneSet K n := by
          refine ⟨fun j => ?_, fun j₁ j₂ hne => ?_⟩
          · by_cases hji : j = i
            · subst hji; exact Or.inr (by simp [ei])
            · exact Or.inl (by simp [ei, hji])
          · by_cases hj₁ : j₁ = i
            · subst hj₁; simp [ei, Ne.symm hne]
            · simp [ei, hj₁]
        have hv := hLvan ei hei_mem
        rw [eval_eq'] at hv
        have hterm0 : ∀ d ∈ L.support, d ≠ Finsupp.single i 1 →
            L.coeff d * ∏ k, ei k ^ d k = 0 := by
          intro d hd hne'
          have hddeg : d.degree ≤ 1 := (totalDegree_monomial_le_of_mem_support hd).trans hLdeg
          by_cases hd0 : d = 0
          · subst hd0; simp [hL0]
          · obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hd0
            have hji : j ≠ i := fun hji' => hne' (hji' ▸ hsingle_of_deg_le_one hddeg hj)
            have hprod0 : ∏ k, ei k ^ d k = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j) (by
                rw [show ei j = 0 by simp [ei, hji]]
                exact zero_pow (Finsupp.mem_support_iff.mp hj))
            rw [hprod0, mul_zero]
        have hsum_eq : (∑ d ∈ L.support, L.coeff d * ∏ j, ei j ^ d j) =
            L.coeff (Finsupp.single i 1) := by
          by_cases hmem : Finsupp.single i 1 ∈ L.support
          · rw [Finset.sum_eq_single (Finsupp.single i 1)]
            · have hprod1 : (∏ j : Fin n, ei j ^ (Finsupp.single i 1) j) = 1 :=
                Finset.prod_eq_one fun j _ => by
                  by_cases hji : j = i
                  · subst hji; simp [ei]
                  · simp [ei, hji]
              rw [hprod1, mul_one]
            · exact hterm0
            · intro h; exact (h hmem).elim
          · rw [Finsupp.notMem_support_iff.mp hmem]
            exact Finset.sum_eq_zero fun d hd => hterm0 d hd (fun heq => hmem (heq ▸ hd))
        rw [hsum_eq] at hv
        simpa using hv
      · have hnot : e ∉ L.support := fun hmem =>
          hdeg1 ((totalDegree_monomial_le_of_mem_support hmem).trans hLdeg)
        simpa using Finsupp.notMem_support_iff.mp hnot
  refine ⟨hP', by rw [hPeq, hLzero, zero_add], fun g hg => ?_⟩
  rw [show hP' g * g = ∑ e ∈ P.support, C (P.coeff e) * (hf e g * g) by
    simp [hP', Finset.sum_mul, mul_assoc]]
  refine (totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro e he
  exact (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]
    exact (hfdeg e g hg).trans (totalDegree_monomial_le_of_mem_support he))

theorem macaulayComplexity_hammingWeightLeOne_le (n : ℕ) :
    macaulayComplexity (hammingWeightLeOneSet K n) ≤ n * (n + 1) / 2 :=
  (macaulayComplexity_le_card (isMacaulayBasis_hammingWeightLeOne n)).trans
    (card_hammingWeightLeOneGenerators_le n)

theorem extensionDegree_hammingWeightLeOne_le (n : ℕ) :
    extensionDegree (hammingWeightLeOneSet K n) ≤ 1 := by
  classical
  refine extensionDegree_le (hasExtensionDegreeLE_iff.mpr fun f => ?_)
  have h0mem : (0 : Fin n → K) ∈ hammingWeightLeOneSet K n := ⟨fun _ => Or.inl rfl, by simp⟩
  have heimem : ∀ i : Fin n, Pi.single i (1 : K) ∈ hammingWeightLeOneSet K n := fun i => by
    refine ⟨fun j => ?_, fun j₁ j₂ hne => ?_⟩
    · by_cases h : j = i
      · subst h; exact Or.inr (by simp)
      · exact Or.inl (by simp [h])
    · by_cases h : j₁ = i
      · subst h; simp [Ne.symm hne]
      · simp [h]
  let c₀ := f ⟨0, h0mem⟩
  let P : MvPolynomial (Fin n) K :=
    C c₀ + ∑ i : Fin n, C (f ⟨Pi.single i 1, heimem i⟩ - c₀) * X i
  refine ⟨P, ?_, fun v => ?_⟩
  · refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (totalDegree_X i).le)
  · by_cases hv0 : v.1 = 0
    · have hv : v = ⟨0, h0mem⟩ := Subtype.ext hv0
      subst hv
      simp [P, c₀]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
      have hvi : v.1 i = 1 := (v.2.1 i).resolve_left hi
      have hv_eq : v.1 = Pi.single i 1 := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [hvi]
        · simp only [Pi.single_eq_of_ne hji]
          have hmul := v.2.2 i j (Ne.symm hji)
          rw [hvi, one_mul] at hmul
          exact hmul
      have hv : v = ⟨Pi.single i 1, heimem i⟩ := Subtype.ext hv_eq
      subst hv
      simp only [P, map_add, eval_C, map_sum, map_mul, eval_X]
      rw [Finset.sum_eq_single i]
      · simp [c₀]
      · intro j _ hji; simp [hji]
      · intro h; exact (h (Finset.mem_univ i)).elim

theorem extensionDegree_hammingWeightLeOne {n : ℕ} (hn : 1 ≤ n) :
    extensionDegree (hammingWeightLeOneSet K n) = 1 := by
  apply le_antisymm (extensionDegree_hammingWeightLeOne_le n)
  refine le_extensionDegree (fun d' hd' hExt => ?_)
    ⟨1, hasExtensionDegreeLE_mono (extensionDegree_hammingWeightLeOne_le n)
      (hasExtensionDegreeLE_extensionDegree
        (exists_hasExtensionDegreeLE_of_finite (hammingWeightLeOneSet_finite K n)))⟩
  have hd0 : d' = 0 := by omega
  subst hd0
  have h0mem : (0 : Fin n → K) ∈ hammingWeightLeOneSet K n := ⟨fun _ => Or.inl rfl, by simp⟩
  let i₀ : Fin n := ⟨0, hn⟩
  have h1mem : Pi.single i₀ (1 : K) ∈ hammingWeightLeOneSet K n := by
    refine ⟨fun j => ?_, fun j₁ j₂ hne => ?_⟩
    · by_cases h : j = i₀
      · subst h; exact Or.inr (by simp)
      · exact Or.inl (by simp [h])
    · by_cases h : j₁ = i₀
      · subst h; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · simp [Pi.single_eq_of_ne h]
  obtain ⟨P, hPdeg, hPext⟩ := hExt.exists_poly (fun v => v.1 i₀)
  have hconst : P = C (P.coeff 0) := by
    ext e
    by_cases he : e = 0
    · subst he; simp
    · have hpos : 0 < e.degree := by
        obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr he
        have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
        have hle : e k ≤ e.degree :=
          Finset.single_le_sum (f := fun y => e y) (fun _ _ => Nat.zero_le _) hk
        omega
      have hnot : e ∉ P.support := fun hmem => by
        have := (totalDegree_monomial_le_of_mem_support hmem).trans hPdeg
        omega
      rw [Finsupp.notMem_support_iff.mp hnot, coeff_C,
        ite_eq_right_iff.mpr fun h => (he h.symm).elim]
  have h0 := hPext ⟨0, h0mem⟩
  have h1 := hPext ⟨Pi.single i₀ 1, h1mem⟩
  rw [hconst] at h0 h1
  simp only [eval_C, Pi.zero_apply, Pi.single_eq_same] at h0 h1
  exact zero_ne_one (h0.symm.trans h1)

end Examples

section HammingWeightProdDefs

/-- The `c`-fold Cartesian product `({0, 1}^a_{≤ 1})^c ⊆ (Fin c × Fin a → K)`. -/
def hammingWeightLeOneProd (K : Type*) [Zero K] [One K] [Mul K] (c a : ℕ) :
    Set (Fin c × Fin a → K) :=
  {x | ∀ k : Fin c, (fun j => x (k, j)) ∈ hammingWeightLeOneSet K a}

theorem mem_hammingWeightLeOneProd_iff {K : Type*} [Zero K] [One K] [Mul K] {c a : ℕ}
    {x : Fin c × Fin a → K} :
    x ∈ hammingWeightLeOneProd K c a ↔
      ∀ k : Fin c, (fun j => x (k, j)) ∈ hammingWeightLeOneSet K a :=
  Iff.rfl

theorem hammingWeightLeOneProd_finite (K : Type*) [Field K] (c a : ℕ) :
    (hammingWeightLeOneProd K c a).Finite := by
  classical
  have hsub : hammingWeightLeOneProd K c a ⊆
      Set.pi Set.univ (fun _ : Fin c × Fin a => ({(0 : K), 1} : Set K)) :=
    fun x hx p _ => (hx p.1).1 p.2
  exact (Set.Finite.pi fun _ => Set.toFinite _).subset hsub

end HammingWeightProdDefs

section Examples

variable {K : Type*} [Field K]

theorem macaulayComplexity_hammingWeightLeOneProd_le (c a : ℕ) :
    macaulayComplexity (hammingWeightLeOneProd K c a) ≤ c * (a * (a + 1) / 2) := by
  classical
  induction c with
  | zero =>
    have hbot : vanishingIdeal (hammingWeightLeOneProd K 0 a) = ⊥ := by
      ext P
      simp only [mem_vanishingIdeal_iff, Ideal.mem_bot]
      constructor
      · intro hP
        have h0 := hP (fun p => p.1.elim0) (fun k => k.elim0)
        ext e
        have he : e = 0 := by ext p; exact p.1.elim0
        subst he
        have hPe : eval (fun p : Fin 0 × Fin a => p.1.elim0) P = P.coeff 0 := by
          rw [eval_eq']
          rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hb; exact (hb (by ext p; exact p.1.elim0)).elim
          · intro h0'; simp [Finsupp.notMem_support_iff.mp h0']
        simpa [hPe] using h0
      · rintro rfl; simp
    have hmac : IsMacaulayBasis ((∅ : Finset (MvPolynomial (Fin 0 × Fin a) K)) : Set _)
        (vanishingIdeal (hammingWeightLeOneProd K 0 a)) := by
      rw [hbot, isMacaulayBasis_coe_iff]
      exact ⟨by simp, fun P hP => ⟨0, by simp [Ideal.mem_bot.mp hP], by simp⟩⟩
    simpa using macaulayComplexity_le_card hmac
  | succ c ih =>
    -- Explicit equivalence `(Fin c × Fin a) ⊕ Fin a ≃ Fin (c + 1) × Fin a`:
    let e' : (Fin c × Fin a) ⊕ Fin a ≃ Fin (c + 1) × Fin a :=
      { toFun := Sum.elim (fun p => (p.1.castSucc, p.2)) (fun j => (Fin.last c, j))
        invFun := fun p => Fin.lastCases (Sum.inr p.2) (fun i => Sum.inl (i, p.2)) p.1
        left_inv := fun s => by cases s <;> simp
        right_inv := fun ⟨k, j⟩ => by
          refine Fin.lastCases ?_ (fun i => ?_) k <;> simp }
    have hpre : hammingWeightLeOneProd K (c + 1) a =
        (fun x : Fin (c + 1) × Fin a → K => x ∘ e') ⁻¹'
          prodSet (hammingWeightLeOneProd K c a) (hammingWeightLeOneSet K a) := by
      ext x
      simp only [hammingWeightLeOneProd, Set.mem_preimage, mem_prodSet_iff, Set.mem_ofPred_eq,
        Function.comp_apply]
      constructor
      · intro hx
        refine ⟨fun k => ?_, ?_⟩
        · simpa [e', Function.comp_def] using hx k.castSucc
        · simpa [e', Function.comp_def] using hx (Fin.last c)
      · rintro ⟨h1, h2⟩ k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simpa [e', Function.comp_def] using h2
        · simpa [e', Function.comp_def] using h1 i
    have hf1 := hammingWeightLeOneProd_finite K c a
    have hf2 := hammingWeightLeOneSet_finite K a
    obtain ⟨G, hGcard, hGmac, _⟩ := exists_minimal_macaulayBasis_degree_le (prodSet_finite hf1 hf2)
    let G' := G.image (rename e')
    have hG'mac : IsMacaulayBasis (G' : Set _)
        (vanishingIdeal (hammingWeightLeOneProd K (c + 1) a)) := by
      rw [hpre]
      simpa [G', Finset.coe_image] using isMacaulayBasis_renameEquiv e' hGmac
    calc macaulayComplexity (hammingWeightLeOneProd K (c + 1) a)
        ≤ G'.card := macaulayComplexity_le_card hG'mac
      _ ≤ G.card := Finset.card_image_le
      _ = macaulayComplexity (prodSet (hammingWeightLeOneProd K c a) (hammingWeightLeOneSet K a)) :=
          hGcard
      _ ≤ macaulayComplexity (hammingWeightLeOneProd K c a) +
          macaulayComplexity (hammingWeightLeOneSet K a) :=
          macaulayComplexity_prod_le hf1 hf2
      _ ≤ c * (a * (a + 1) / 2) + a * (a + 1) / 2 :=
          Nat.add_le_add ih (macaulayComplexity_hammingWeightLeOne_le a)
      _ = (c + 1) * (a * (a + 1) / 2) := by ring

theorem extensionDegree_hammingWeightLeOneProd_le (c a : ℕ) :
    extensionDegree (hammingWeightLeOneProd K c a) ≤ c := by
  classical
  induction c with
  | zero =>
    refine extensionDegree_le (hasExtensionDegreeLE_iff.mpr fun f =>
      ⟨C (f ⟨fun p => p.1.elim0, fun k => k.elim0⟩), by simp, fun v => ?_⟩)
    have hv : v = ⟨fun p => p.1.elim0, fun k => k.elim0⟩ :=
      Subtype.ext (funext fun p => p.1.elim0)
    simp [hv]
  | succ c ih =>
    let e' : (Fin c × Fin a) ⊕ Fin a ≃ Fin (c + 1) × Fin a :=
      { toFun := Sum.elim (fun p => (p.1.castSucc, p.2)) (fun j => (Fin.last c, j))
        invFun := fun p => Fin.lastCases (Sum.inr p.2) (fun i => Sum.inl (i, p.2)) p.1
        left_inv := fun s => by cases s <;> simp
        right_inv := fun ⟨k, j⟩ => by
          refine Fin.lastCases ?_ (fun i => ?_) k <;> simp }
    have hpre : hammingWeightLeOneProd K (c + 1) a =
        (fun x : Fin (c + 1) × Fin a → K => x ∘ e') ⁻¹'
          prodSet (hammingWeightLeOneProd K c a) (hammingWeightLeOneSet K a) := by
      ext x
      simp only [hammingWeightLeOneProd, Set.mem_preimage, mem_prodSet_iff, Set.mem_ofPred_eq,
        Function.comp_apply]
      constructor
      · intro hx
        refine ⟨fun k => ?_, ?_⟩
        · simpa [e', Function.comp_def] using hx k.castSucc
        · simpa [e', Function.comp_def] using hx (Fin.last c)
      · rintro ⟨h1, h2⟩ k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simpa [e', Function.comp_def] using h2
        · simpa [e', Function.comp_def] using h1 i
    have hf1 := hammingWeightLeOneProd_finite K c a
    have hf2 := hammingWeightLeOneSet_finite K a
    have hprod := extensionDegree_prod_le hf1 hf2
    have hext_prod := hasExtensionDegreeLE_extensionDegree
      (exists_hasExtensionDegreeLE_of_finite (prodSet_finite hf1 hf2))
    rw [hpre]
    refine (extensionDegree_le (hasExtensionDegreeLE_reindex e' hext_prod)).trans ?_
    exact hprod.trans (Nat.add_le_add ih (extensionDegree_hammingWeightLeOne_le a))

end Examples

end PaperLib.MvPolynomial
