module

public import PaperLib.AlgebraicTopology.SpectralSequence.FilteredComplex
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Spectral Sequence Finiteness for Bounded and First-Quadrant Filtered Chain Complexes

Developed under standard Lean axioms following D. Quillen (1973, §4–5), A. Borel and J.-P. Serre
(1973, §11), and C. A. Weibel (*The K-Book*, Ch. IV.9 & V.8), this module formalizes Quillen's
Noetherian spectral-sequence finiteness engine for increasingly filtered chain complexes of modules:

1. **Noetherian subquotients, complex homology, and bounded submodule filtrations**:
   * Subquotient, injective-embedding, and homological-complex finite generation over Noetherian
     commutative rings (`finite_subquotient_of_isNoetherianRing`,
     `finite_of_injective_of_isNoetherianRing`, `finite_homology_of_finite_X`).
   * Ring-general submodule extension and bounded ascending filtration finiteness
     (`finite_of_submodule_extension`, `finite_of_bounded_submodule_filtration`), plus instance-free
     `ℤ`-module ↔ `AddGroup.FG` equivalence (`finite_int_iff_addGroupFG`).
2. **Quillen's spectral sequence finite-generation convergence theorems**:
   * Page-to-page propagation `Module.Finite R E^r_{p,q} → Module.Finite R E^s_{p,q}` (`r ≤ s`)
     and subsingleton propagation (`subsingleton_spectralPage_succ`,
     `subsingleton_spectralPage_of_le`, `finite_spectralPage_succ`, `finite_spectralPage_of_le`,
     `finite_spectralPage_one_of_finite_gradedHomology`,
     `finite_spectralPage_one_of_finite_graded`).
   * First-quadrant convergence finiteness (`finite_homology_of_finite_spectralPageOne`,
     `addGroupFG_homology_of_finite_spectralPageOne`, `finite_homology_of_canonical_firstQuadrant`).
   * Two-sided bounded-filtration abutment isomorphism and finiteness
     (`boundedSpectralPageEquivHomologyGraded`, `finite_homology_of_bounded_filtration`,
     `addGroupFG_homology_of_bounded_filtration`).
3. **Concrete filtered-complex witnesses over `ℤ`**:
   * Explicit witnesses on `(unitStepChainComplex ℤ, unitStepChainFiltration ℤ)` and
     `(zeroDiffIntComplex, zeroDiffIntFiltration)` (`witness_spectral_finiteness_int`).
-/

@[expose] public section

namespace NumberTheory.KTheory.QuillenFiniteGeneration

open CategoryTheory

universe v u

/-! ### 1. Noetherian subquotients, homological complexes, and submodule filtrations -/

section NoetherianFoundations

/-- Over a Noetherian commutative ring `R`, any subquotient `N ⧸ K` (`K : Submodule R N`) of a
finitely generated `R`-module `M` is finitely generated
(`\label{lem:qfg-noetherian-subquotient-filtration}`). -/
theorem finite_subquotient_of_isNoetherianRing {R : Type u} [CommRing R] [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (N : Submodule R M) (K : Submodule R N) :
    Module.Finite R (N ⧸ K) := by
  have hfinN : Module.Finite R N := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)
  exact Module.Finite.quotient R K

/-- Over a Noetherian commutative ring `R`, any `R`-module admitting an injective `R`-linear map
into a finitely generated `R`-module `M` is itself finitely generated
(`\label{lem:qfg-noetherian-subquotient-filtration}`). -/
theorem finite_of_injective_of_isNoetherianRing {R : Type u} [CommRing R] [IsNoetherianRing R]
    {N : Type*} {M : Type*} [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (f : N →ₗ[R] M) (hf : Function.Injective f) :
    Module.Finite R N := by
  have hfinRange : Module.Finite R (LinearMap.range f) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range f))
  exact Module.Finite.equiv (LinearEquiv.ofInjective f hf).symm

/-- Over a Noetherian commutative ring `R`, if the degree-`i` term `K.X i` of a homological complex
`K` of `R`-modules is finitely generated, then its homology `K.homology i` is finitely generated
(`\label{lem:qfg-noetherian-subquotient-filtration}`). -/
theorem finite_homology_of_finite_X {R : Type u} [CommRing R] [IsNoetherianRing R]
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{v} R) c) (i : ι)
    [Module.Finite R (K.X i)] :
    Module.Finite R (K.homology i) := by
  have hfinCycles : Module.Finite R (K.cycles i) :=
    finite_of_injective_of_isNoetherianRing (K.iCycles i).hom (K.moduleCat_iCycles_injective i)
  exact Module.Finite.of_surjective (K.homologyπ i).hom (K.moduleCat_homologyπ_surjective i)

/-- Over any commutative ring `R`, if `A ≤ B` are submodules of `M` such that both `A` and
`B ⧸ A.comap B.subtype` are finitely generated `R`-modules, then `B` is finitely generated
(`\label{lem:qfg-noetherian-subquotient-filtration}`). -/
theorem finite_of_submodule_extension {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] {A B : Submodule R M} (hAB : A ≤ B)
    (hA : Module.Finite R A) (hQ : Module.Finite R (B ⧸ A.comap B.subtype)) :
    Module.Finite R B := by
  obtain ⟨m, fA, hfA⟩ := @Module.Finite.exists_fin' R A _ _ _ hA
  obtain ⟨n, fQ, hfQ⟩ := @Module.Finite.exists_fin' R (B ⧸ A.comap B.subtype) _ _ _ hQ
  choose bLift hbLift using fun j : Fin n ↦
    Submodule.mkQ_surjective (A.comap B.subtype) (fQ (Pi.single j 1))
  let φ : (Fin m → R) × (Fin n → R) →ₗ[R] B :=
    { toFun := fun pq ↦
        Submodule.inclusion hAB (fA pq.1) + ∑ j : Fin n, pq.2 j • bLift j
      map_add' := fun pq₁ pq₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, add_smul,
          Finset.sum_add_distrib]
        abel
      map_smul' := fun r pq ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, Pi.smul_apply,
          smul_eq_mul, mul_smul, Finset.smul_sum, smul_add] }
  refine Module.Finite.of_surjective φ fun x ↦ ?_
  obtain ⟨cq, hcq⟩ := hfQ (Submodule.mkQ (A.comap B.subtype) x)
  let bPart : B := ∑ j : Fin n, cq j • bLift j
  have hmk_bPart :
      Submodule.mkQ (A.comap B.subtype) bPart = Submodule.mkQ (A.comap B.subtype) x := by
    change Submodule.mkQ (A.comap B.subtype) (∑ j : Fin n, cq j • bLift j) =
      Submodule.mkQ (A.comap B.subtype) x
    rw [map_sum]
    have hsum :
        (∑ j : Fin n, Submodule.mkQ (A.comap B.subtype) (cq j • bLift j)) =
          ∑ j : Fin n, fQ (cq j • Pi.single j 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hbLift j, map_smul]
    rw [hsum, ← map_sum fQ]
    have hcq_eq : (∑ j : Fin n, cq j • Pi.single j (1 : R)) = cq := by
      ext k
      simp [Pi.single_apply]
    rw [hcq_eq, hcq]
  have hdiff_ker : x - bPart ∈ A.comap B.subtype := by
    rw [← Submodule.Quotient.mk_eq_zero (A.comap B.subtype)]
    change Submodule.mkQ (A.comap B.subtype) (x - bPart) = 0
    rw [map_sub, hmk_bPart, sub_self]
  obtain ⟨ca, hca⟩ := hfA ⟨(x - bPart).1, hdiff_ker⟩
  refine ⟨(ca, cq), ?_⟩
  change Submodule.inclusion hAB (fA ca) + bPart = x
  rw [hca]
  change (x - bPart) + bPart = x
  exact sub_add_cancel x bPart

private lemma finite_filtration_step_nat {R : Type u} [CommRing R]
    {H : Type v} [AddCommGroup H] [Module R H] (G : ℤ → Submodule R H)
    (hmono : ∀ {p p' : ℤ}, p ≤ p' → G p ≤ G p') {a b : ℤ} (hbot : G (a - 1) = ⊥)
    (hgrad : ∀ p : ℤ, a ≤ p → p ≤ b → Module.Finite R (G p ⧸ (G (p - 1)).comap (G p).subtype)) :
    ∀ k : ℕ, a - 1 + (k : ℤ) ≤ b → Module.Finite R (G (a - 1 + (k : ℤ)))
  | 0, _ => by
      rw [Nat.cast_zero, add_zero, hbot]
      infer_instance
  | k + 1, hk => by
      have hk_prev : a - 1 + (k : ℤ) ≤ b := by
        push_cast at hk
        lia
      have ih := finite_filtration_step_nat G hmono hbot hgrad k hk_prev
      let p : ℤ := a - 1 + ((k + 1 : ℕ) : ℤ)
      have hp_prev : p - 1 = a - 1 + (k : ℤ) := by
        dsimp [p]
        lia
      have hap : a ≤ p := by
        dsimp [p]
        lia
      exact finite_of_submodule_extension (hmono (by lia)) (hp_prev.symm ▸ ih) (hgrad p hap hk)

/-- **Bounded Ascending Submodule Filtration Principle**: if an `R`-module `H` admits a monotone
filtration `G : ℤ → Submodule R H` with `G (a - 1) = ⊥`, `G b = ⊤` (`a - 1 ≤ b`), and finitely
generated successive quotients `G p ⧸ G (p - 1)` for `a ≤ p ≤ b`, then `H` is finitely generated
(`\label{lem:qfg-noetherian-subquotient-filtration}`). -/
theorem finite_of_bounded_submodule_filtration {R : Type u} [CommRing R]
    {H : Type v} [AddCommGroup H] [Module R H] (G : ℤ → Submodule R H)
    (hmono : ∀ {p p' : ℤ}, p ≤ p' → G p ≤ G p') {a b : ℤ} (hab : a - 1 ≤ b)
    (hbot : G (a - 1) = ⊥) (htop : G b = ⊤)
    (hgrad : ∀ p : ℤ, a ≤ p → p ≤ b → Module.Finite R (G p ⧸ (G (p - 1)).comap (G p).subtype)) :
    Module.Finite R H := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b = a - 1 + (k : ℤ) := ⟨Int.toNat (b - (a - 1)), by lia⟩
  have hfin_b : Module.Finite R (G b) := by
    rw [hk]
    exact finite_filtration_step_nat G hmono hbot hgrad k (by lia)
  have hfin_top : Module.Finite R (⊤ : Submodule R H) := htop ▸ hfin_b
  exact Module.Finite.equiv Submodule.topEquiv

/-- Equivalence between `Module.Finite ℤ M` (for any `Module ℤ M` instance on an `AddCommGroup M`)
and `AddGroup.FG M`, eliminating `Module ℤ` instance diamonds
(`\label{lem:qfg-noetherian-subquotient-filtration}`). -/
theorem finite_int_iff_addGroupFG {M : Type v} [instA : AddCommGroup M]
    {instM : @Module ℤ M Int.instSemiring instA.toAddCommMonoid} :
    @Module.Finite ℤ M Int.instSemiring instA.toAddCommMonoid instM ↔ AddGroup.FG M := by
  have hm : instM = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  subst hm
  exact Module.Finite.iff_addGroup_fg

end NoetherianFoundations

/-! ### 2. Quillen's spectral sequence finite-generation convergence engine -/

section SpectralSequenceFiniteness

variable {R : Type u} [CommRing R]

/-- Subsingleton vanishing propagates from `E^r_{p, q}` to `E^{r+1}_{p, q}`
(`\label{thm:qfg-spectral-page-finiteness}`). -/
theorem subsingleton_spectralPage_succ (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    (r p q : ℤ) [Subsingleton (ChainComplex.spectralPage C F r p q)] :
    Subsingleton (ChainComplex.spectralPage C F (r + 1) p q) :=
  (ChainComplex.spectralPageHomologyEquiv C F r p q).symm.toEquiv.subsingleton

/-- Subsingleton vanishing propagates from `E^r_{p, q}` to `E^s_{p, q}` for every `r ≤ s`
(`\label{thm:qfg-spectral-page-finiteness}`). -/
theorem subsingleton_spectralPage_of_le (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    {r s : ℤ} (hrs : r ≤ s) (p q : ℤ) [Subsingleton (ChainComplex.spectralPage C F r p q)] :
    Subsingleton (ChainComplex.spectralPage C F s p q) := by
  have hstep : ∀ k : ℕ, Subsingleton (ChainComplex.spectralPage C F (r + (k : ℤ)) p q) := by
    intro k
    induction k with
    | zero =>
        rw [Nat.cast_zero, add_zero]
        infer_instance
    | succ k ih =>
        have heq : r + ((k + 1 : ℕ) : ℤ) = (r + (k : ℤ)) + 1 := by lia
        rw [heq]
        exact @subsingleton_spectralPage_succ R _ C F _ (r + (k : ℤ)) p q ih
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, s = r + (k : ℤ) := ⟨Int.toNat (s - r), by lia⟩
  exact hstep k

/-- **Page-to-Page Finite-Generation Propagation (`r ↦ r + 1`)**: over a Noetherian commutative
ring `R`, if `E^r_{p, q}` is finitely generated, then `E^{r+1}_{p, q}` is finitely generated
(`\label{thm:qfg-spectral-page-finiteness}`). -/
theorem finite_spectralPage_succ [IsNoetherianRing R]
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    (r p q : ℤ) [Module.Finite R (ChainComplex.spectralPage C F r p q)] :
    Module.Finite R (ChainComplex.spectralPage C F (r + 1) p q) := by
  have hfinQ : Module.Finite R
      (LinearMap.ker (ChainComplex.spectralPageDiff C F r p q) ⧸
        (LinearMap.range (ChainComplex.spectralPageIncomingDiff C F r p q)).comap
          (LinearMap.ker (ChainComplex.spectralPageDiff C F r p q)).subtype) :=
    finite_subquotient_of_isNoetherianRing
      (LinearMap.ker (ChainComplex.spectralPageDiff C F r p q)) _
  exact Module.Finite.equiv (ChainComplex.spectralPageHomologyEquiv C F r p q)

/-- **Multi-Page Finite-Generation Propagation (`r ≤ s`)**: over a Noetherian commutative ring `R`,
if `E^r_{p, q}` is finitely generated and `r ≤ s`, then `E^s_{p, q}` is finitely generated
(`\label{thm:qfg-spectral-page-finiteness}`). -/
theorem finite_spectralPage_of_le [IsNoetherianRing R]
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    {r s : ℤ} (hrs : r ≤ s) (p q : ℤ) [Module.Finite R (ChainComplex.spectralPage C F r p q)] :
    Module.Finite R (ChainComplex.spectralPage C F s p q) := by
  have hstep : ∀ k : ℕ, Module.Finite R (ChainComplex.spectralPage C F (r + (k : ℤ)) p q) := by
    intro k
    induction k with
    | zero =>
        rw [Nat.cast_zero, add_zero]
        infer_instance
    | succ k ih =>
        have heq : r + ((k + 1 : ℕ) : ℤ) = (r + (k : ℤ)) + 1 := by lia
        rw [heq]
        exact @finite_spectralPage_succ R _ _ C F _ (r + (k : ℤ)) p q ih
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, s = r + (k : ℤ) := ⟨Int.toNat (s - r), by lia⟩
  exact hstep k

/-- If the graded homology `H_{p+q}(F_p C / F_{p-1} C)` is finitely generated over `R`, then
`E^1_{p, q}` is finitely generated (`\label{thm:qfg-spectral-page-finiteness}`). -/
theorem finite_spectralPage_one_of_finite_gradedHomology
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    (p q : ℤ) [Module.Finite R ((ChainComplex.filtrationGradedComplex C F p).homology (p + q))] :
    Module.Finite R (ChainComplex.spectralPage C F 1 p q) :=
  Module.Finite.equiv (ChainComplex.spectralPageOneEquiv C F p q).symm

/-- Over a Noetherian commutative ring `R`, if `(F_p C / F_{p-1} C)_{p+q}` is finitely generated,
then `E^1_{p, q}` is finitely generated (`\label{thm:qfg-spectral-page-finiteness}`). -/
theorem finite_spectralPage_one_of_finite_graded [IsNoetherianRing R]
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    (p q : ℤ) [Module.Finite R ((ChainComplex.filtrationGradedComplex C F p).X (p + q))] :
    Module.Finite R (ChainComplex.spectralPage C F 1 p q) := by
  have hfinH : Module.Finite R ((ChainComplex.filtrationGradedComplex C F p).homology (p + q)) :=
    finite_homology_of_finite_X (ChainComplex.filtrationGradedComplex C F p) (p + q)
  exact finite_spectralPage_one_of_finite_gradedHomology C F p q

private noncomputable def homologyGradedEquivOfAddEq
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    {p q m : ℤ} (hpm : p + q = m) :
    (ChainComplex.homologyFiltration C F p (p + q) ⧸
      (ChainComplex.homologyFiltration C F (p - 1) (p + q)).comap
        (ChainComplex.homologyFiltration C F p (p + q)).subtype) ≃ₗ[R]
    (ChainComplex.homologyFiltration C F p m ⧸
      (ChainComplex.homologyFiltration C F (p - 1) m).comap
        (ChainComplex.homologyFiltration C F p m).subtype) := by
  subst hpm
  exact LinearEquiv.refl R _

private lemma homologyFiltration_eq_bot_of_neg_degree
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    (hbot : ∀ n : ℤ, F (-1) n = ⊥)
    (hexh : ∀ (n : ℤ) (x : C.X n), ∃ p : ℕ, x ∈ F p n)
    (hq : ∀ p q : ℤ, q < 0 → Subsingleton (ChainComplex.spectralPage C F 1 p q))
    {m : ℤ} (hm : m < 0) :
    ∀ k : ℕ, ChainComplex.homologyFiltration C F (-1 + (k : ℤ)) m = ⊥
  | 0 => by
      rw [Nat.cast_zero, add_zero]
      exact ChainComplex.homologyFiltration_neg_one_eq_bot C F hbot m
  | k + 1 => by
      let p : ℤ := -1 + ((k + 1 : ℕ) : ℤ)
      have hp_prev : p - 1 = -1 + (k : ℤ) := by
        dsimp [p]
        lia
      have ih : ChainComplex.homologyFiltration C F (p - 1) m = ⊥ :=
        hp_prev.symm ▸ homologyFiltration_eq_bot_of_neg_degree C F hbot hexh hq hm k
      let q : ℤ := m - p
      have hq_neg : q < 0 := by
        dsimp [q, p]
        lia
      have hpq : p + q = m := by
        dsimp [q]
        lia
      let r : ℤ := max 1 (max p (q + 1) + 1)
      have hmr : max p (q + 1) < r := by
        dsimp [r]
        lia
      have hsub1 : Subsingleton (ChainComplex.spectralPage C F 1 p q) := hq p q hq_neg
      have hsubr : Subsingleton (ChainComplex.spectralPage C F r p q) :=
        subsingleton_spectralPage_of_le C F (le_max_left 1 _) p q
      let subPrev :=
        (ChainComplex.homologyFiltration C F (p - 1) m).comap
          (ChainComplex.homologyFiltration C F p m).subtype
      have hequiv :=
        (ChainComplex.spectralPageEquivHomologyGraded C F hbot hexh hq hmr).trans
          (homologyGradedEquivOfAddEq C F hpq)
      have hsubQ : Subsingleton (ChainComplex.homologyFiltration C F p m ⧸ subPrev) :=
        hequiv.symm.toEquiv.subsingleton
      rw [eq_bot_iff]
      intro z hz
      have hq0 : Submodule.Quotient.mk (p := subPrev) ⟨z, hz⟩ = 0 := Subsingleton.elim _ _
      have hz_prev : z ∈ ChainComplex.homologyFiltration C F (p - 1) m :=
        (Submodule.Quotient.mk_eq_zero subPrev).mp hq0
      rwa [ih] at hz_prev

/-- **Quillen's First-Quadrant Spectral Sequence Finiteness Theorem**: over a Noetherian
commutative ring `R`, for an exhaustive chain filtration with `F (-1) = ⊥` and `E^1_{p, q} = 0`
for `q < 0`, if `E^1_{p, m - p}` is finitely generated over `R` for all `0 ≤ p ≤ m`, then
`C.homology m` is a finitely generated `R`-module
(`\label{thm:qfg-spectral-page-finiteness}`). -/
theorem finite_homology_of_finite_spectralPageOne [IsNoetherianRing R]
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    (hbot : ∀ n : ℤ, F (-1) n = ⊥)
    (hexh : ∀ (n : ℤ) (x : C.X n), ∃ p : ℕ, x ∈ F p n)
    (hq : ∀ p q : ℤ, q < 0 → Subsingleton (ChainComplex.spectralPage C F 1 p q))
    (m : ℤ)
    (hfin : ∀ p : ℤ, 0 ≤ p → p ≤ m →
      Module.Finite R (ChainComplex.spectralPage C F 1 p (m - p))) :
    Module.Finite R (C.homology m) := by
  by_cases hm : 0 ≤ m
  · refine finite_of_bounded_submodule_filtration
      (fun p ↦ ChainComplex.homologyFiltration C F p m)
      (fun hp ↦ ChainComplex.homologyFiltration_mono C F hp m)
      (a := 0) (b := m) (by lia)
      (by simpa using ChainComplex.homologyFiltration_neg_one_eq_bot C F hbot m)
      (ChainComplex.homologyFiltration_self_eq_top C F hexh hq hm) ?_
    intro p hp0 hpm
    let q : ℤ := m - p
    have hpq : p + q = m := by
      dsimp [q]
      lia
    let r : ℤ := max 1 (max p (q + 1) + 1)
    have hmr : max p (q + 1) < r := by
      dsimp [r]
      lia
    have hfin1 : Module.Finite R (ChainComplex.spectralPage C F 1 p q) := hfin p hp0 hpm
    have hfinr : Module.Finite R (ChainComplex.spectralPage C F r p q) :=
      finite_spectralPage_of_le C F (le_max_left 1 _) p q
    exact Module.Finite.equiv
      ((ChainComplex.spectralPageEquivHomologyGraded C F hbot hexh hq hmr).trans
        (homologyGradedEquivOfAddEq C F hpq))
  · have hm_neg : m < 0 := not_le.mp hm
    have hsubH : Subsingleton (C.homology m) := by
      refine Subsingleton.intro fun z₁ z₂ ↦ ?_
      suffices hzero : ∀ z : C.homology m, z = 0 by
        rw [hzero z₁, hzero z₂]
      intro z
      obtain ⟨⟨x, hdx⟩, rfl⟩ := C.moduleCatKerHomologyClass_surjective (ChainComplex.next ℤ m) z
      obtain ⟨s, hs⟩ := hexh m x
      have hz_mem : C.moduleCatKerHomologyClass (ChainComplex.next ℤ m) ⟨x, hdx⟩ ∈
          ChainComplex.homologyFiltration C F (-1 + ((s + 1 : ℕ) : ℤ)) m := by
        rw [ChainComplex.mem_homologyFiltration_iff]
        exact ⟨x, hdx,
          ChainComplex.IsChainFiltration.mono (by lia : (s : ℤ) ≤ -1 + ((s + 1 : ℕ) : ℤ)) m hs,
          rfl⟩
      rw [homologyFiltration_eq_bot_of_neg_degree C F hbot hexh hq hm_neg (s + 1),
        Submodule.mem_bot] at hz_mem
      exact hz_mem
    infer_instance

/-- Over `ℤ`, first-quadrant `E^1` finiteness implies `AddGroup.FG (C.homology m)`
(`\label{thm:qfg-spectral-page-finiteness}`). -/
theorem addGroupFG_homology_of_finite_spectralPageOne
    (C : ChainComplex (ModuleCat.{v} ℤ) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule ℤ (C.X n)) [ChainComplex.IsChainFiltration C F]
    (hbot : ∀ n : ℤ, F (-1) n = ⊥)
    (hexh : ∀ (n : ℤ) (x : C.X n), ∃ p : ℕ, x ∈ F p n)
    (hq : ∀ p q : ℤ, q < 0 → Subsingleton (ChainComplex.spectralPage C F 1 p q))
    (m : ℤ)
    (hfg : ∀ p : ℤ, 0 ≤ p → p ≤ m →
      AddGroup.FG (ChainComplex.spectralPage C F 1 p (m - p))) :
    AddGroup.FG (C.homology m) := by
  have hfin := finite_homology_of_finite_spectralPageOne C F hbot hexh hq m
    fun p hp0 hpm ↦ finite_int_iff_addGroupFG.mpr (hfg p hp0 hpm)
  exact finite_int_iff_addGroupFG.mp hfin

/-- **Canonical First-Quadrant Specialization**: if `F (-1) n = ⊥`, `F n n = ⊤` for `n ≥ 0`, and
`C.X n` is subsingleton for `n < 0`, then `E^1` finiteness along `0 ≤ p ≤ m` automatically yields
`Module.Finite R (C.homology m)` (`\label{thm:qfg-spectral-page-finiteness}`). -/
theorem finite_homology_of_canonical_firstQuadrant [IsNoetherianRing R]
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    (hbot : ∀ n : ℤ, F (-1) n = ⊥)
    (htop_nonneg : ∀ n : ℤ, 0 ≤ n → F n n = ⊤)
    (hneg : ∀ n : ℤ, n < 0 → Subsingleton (C.X n))
    (m : ℤ)
    (hfin : ∀ p : ℤ, 0 ≤ p → p ≤ m →
      Module.Finite R (ChainComplex.spectralPage C F 1 p (m - p))) :
    Module.Finite R (C.homology m) := by
  have hexh : ∀ (n : ℤ) (x : C.X n), ∃ p : ℕ, x ∈ F p n := by
    intro n x
    by_cases hn : 0 ≤ n
    · refine ⟨Int.toNat n, ?_⟩
      rw [Int.toNat_of_nonneg hn, htop_nonneg n hn]
      exact Submodule.mem_top
    · refine ⟨0, ?_⟩
      have hsub : Subsingleton (C.X n) := hneg n (not_le.mp hn)
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _
  have hq : ∀ p q : ℤ, q < 0 → Subsingleton (ChainComplex.spectralPage C F 1 p q) := by
    intro p q hq_neg
    refine Subsingleton.intro fun z₁ z₂ ↦ ?_
    suffices hzero : ∀ z : ChainComplex.spectralPage C F 1 p q, z = 0 by
      rw [hzero z₁, hzero z₂]
    intro z
    obtain ⟨⟨x, hx⟩, rfl⟩ := ChainComplex.spectralPageMk_surjective C F 1 p q z
    rw [ChainComplex.spectralPageMk_eq_zero_iff]
    change x ∈ ChainComplex.approxDenom C F 1 p q
    rw [ChainComplex.approxDenom_def]
    by_cases hpq : 0 ≤ p + q
    · have htop_pm1 : F (p - 1) ((p - 1) + (q + 1)) = ⊤ := by
        have hdeg : (p - 1) + (q + 1) = p + q := by lia
        rw [hdeg, eq_top_iff, ← htop_nonneg (p + q) hpq]
        exact ChainComplex.IsChainFiltration.mono (by lia : p + q ≤ p - 1) (p + q)
      refine Submodule.mem_sup_left ?_
      let hdeg : (p - 1) + (q + 1) = p + q := by lia
      let x' : C.X ((p - 1) + (q + 1)) := (C.XIsoOfEq hdeg).inv.hom x
      have hx' : x' ∈ ChainComplex.approxCycle C F (1 - 1) (p - 1) (q + 1) := by
        rw [show (1 : ℤ) - 1 = 0 by lia, ChainComplex.approxCycle_zero, htop_pm1]
        exact Submodule.mem_top
      refine ⟨x', hx', ?_⟩
      change (C.XIsoOfEq hdeg).hom.hom ((C.XIsoOfEq hdeg).inv.hom x) = x
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
        LinearMap.id_apply]
    · have hsub : Subsingleton (C.X (p + q)) := hneg (p + q) (not_le.mp hpq)
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _
  exact finite_homology_of_finite_spectralPageOne C F hbot hexh hq m hfin

private lemma filtration_eq_bot_of_le
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    {a p : ℤ} (hbot : ∀ n : ℤ, F a n = ⊥) (hpa : p ≤ a) (n : ℤ) :
    F p n = ⊥ :=
  eq_bot_iff.mpr ((ChainComplex.IsChainFiltration.mono hpa n).trans (hbot n).le)

private lemma filtration_eq_top_of_le
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    {b p : ℤ} (htop : ∀ n : ℤ, F b n = ⊤) (hbp : b ≤ p) (n : ℤ) :
    F p n = ⊤ :=
  eq_top_iff.mpr ((htop n).ge.trans (ChainComplex.IsChainFiltration.mono hbp n))

private lemma homologyFiltration_eq_bot_of_eq_bot
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    {a : ℤ} (hbot : ∀ n : ℤ, F a n = ⊥) (m : ℤ) :
    ChainComplex.homologyFiltration C F a m = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  obtain ⟨x, hdx, hx, rfl⟩ := (ChainComplex.mem_homologyFiltration_iff C F a m z).mp hz
  rw [hbot m, Submodule.mem_bot] at hx
  have hzero : (⟨x, hdx⟩ : LinearMap.ker (C.d m (m - 1)).hom) = 0 := Subtype.ext hx
  rw [hzero, map_zero]
  exact Submodule.zero_mem ⊥

private lemma homologyFiltration_eq_top_of_eq_top
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    {b : ℤ} (htop : ∀ n : ℤ, F b n = ⊤) (m : ℤ) :
    ChainComplex.homologyFiltration C F b m = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨⟨x, hdx⟩, rfl⟩ := C.moduleCatKerHomologyClass_surjective (ChainComplex.next ℤ m) z
  rw [ChainComplex.mem_homologyFiltration_iff]
  refine ⟨x, hdx, ?_, rfl⟩
  rw [htop m]
  exact Submodule.mem_top

private lemma xIsoOfEq_inv_mem_F
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n))
    {m n : ℤ} (hmn : m = n) (p : ℤ) {y : C.X n} (hy : y ∈ F p n) :
    (C.XIsoOfEq hmn).inv.hom y ∈ F p m := by
  subst hmn
  simpa using hy

private lemma xIsoOfEq_hom_mem_F
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n))
    {m n : ℤ} (hmn : m = n) (p : ℤ) {y : C.X m} (hy : y ∈ F p m) :
    (C.XIsoOfEq hmn).hom.hom y ∈ F p n := by
  subst hmn
  simpa using hy

private lemma d_xIsoOfEq_inv_mem_F
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n))
    {m m' n n' p p' : ℤ} (hm : m = m') (hn : n = n') (hp : p = p') {y : C.X m'}
    (hy : (C.d m' n').hom y ∈ F p' n') :
    (C.d m n).hom ((C.XIsoOfEq hm).inv.hom y) ∈ F p n := by
  subst hm hn hp
  simpa using hy

private lemma d_xIsoOfEq_hom_eq_zero
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    {m m' n n' : ℤ} (hm : m = m') (hn : n = n') {y : C.X m}
    (hy : (C.d m n).hom y = 0) :
    (C.d m' n').hom ((C.XIsoOfEq hm).hom.hom y) = 0 := by
  subst hm hn
  simpa using hy

/-- When `F a = ⊥` in every degree and `p ≤ b`, every `(b - a + 1)`-approximate cycle at `(p, q)`
is an exact cycle in `C` (`\label{thm:qfg-spectral-page-finiteness}`). -/
theorem d_eq_zero_of_mem_bounded_approxCycle
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    {a b p q : ℤ} (hbot : ∀ n : ℤ, F a n = ⊥) (hpb : p ≤ b)
    {x : C.X (p + q)} (hx : x ∈ ChainComplex.approxCycle C F (b - a + 1) p q) :
    (C.d (p + q) (p + q - 1)).hom x = 0 := by
  have hdx := (ChainComplex.mem_approxCycle_iff C F).mp hx |>.2
  rwa [filtration_eq_bot_of_le C F hbot (by lia : p - (b - a + 1) ≤ a) (p + q - 1),
    Submodule.mem_bot] at hdx

/-- Class map `Z^{b-a+1}_{p, q} →ₗ[R] F_p H_{p+q}(C) / F_{p-1} H_{p+q}(C)` for a filtration
bounded below at `a` and above at `b` (`\label{thm:qfg-spectral-page-finiteness}`). -/
noncomputable def boundedApproxCycleToHomologyGraded
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    {a b : ℤ} (p q : ℤ) (hbot : ∀ n : ℤ, F a n = ⊥) (hpb : p ≤ b) :
    ChainComplex.approxCycle C F (b - a + 1) p q →ₗ[R]
      ChainComplex.homologyFiltration C F p (p + q) ⧸
        (ChainComplex.homologyFiltration C F (p - 1) (p + q)).comap
          (ChainComplex.homologyFiltration C F p (p + q)).subtype :=
  Submodule.mkQ _ ∘ₗ
    (((C.moduleCatKerHomologyClass (ChainComplex.next ℤ (p + q))).comp
      ((ChainComplex.approxCycle C F (b - a + 1) p q).subtype.codRestrict _ fun ⟨_, hx⟩ ↦
        d_eq_zero_of_mem_bounded_approxCycle C F hbot hpb hx)).codRestrict _ fun ⟨x, hx⟩ ↦
        (ChainComplex.mem_homologyFiltration_iff C F p (p + q) _).mpr
          ⟨x, d_eq_zero_of_mem_bounded_approxCycle C F hbot hpb hx, hx.1, rfl⟩)

/-- Surjectivity of `boundedApproxCycleToHomologyGraded`
(`\label{thm:qfg-spectral-page-finiteness}`). -/
theorem boundedApproxCycleToHomologyGraded_surjective
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    {a b : ℤ} (p q : ℤ) (hbot : ∀ n : ℤ, F a n = ⊥) (hpb : p ≤ b) :
    Function.Surjective (boundedApproxCycleToHomologyGraded C F p q hbot hpb) := by
  intro w
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨x, hdx, hx, rfl⟩ := (ChainComplex.mem_homologyFiltration_iff C F p (p + q) z).mp hz
  refine ⟨⟨x, ?_⟩, rfl⟩
  rw [ChainComplex.mem_approxCycle_iff]
  refine ⟨hx, ?_⟩
  rw [hdx]
  exact Submodule.zero_mem _

/-- Kernel identification for `boundedApproxCycleToHomologyGraded` under `F a = ⊥` and `F b = ⊤`
(`\label{thm:qfg-spectral-page-finiteness}`). -/
theorem ker_boundedApproxCycleToHomologyGraded
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    {a b : ℤ} (p q : ℤ) (hbot : ∀ n : ℤ, F a n = ⊥) (htop : ∀ n : ℤ, F b n = ⊤)
    (hap : a < p) (hpb : p ≤ b) :
    LinearMap.ker (boundedApproxCycleToHomologyGraded C F p q hbot hpb) =
      (ChainComplex.approxDenom C F (b - a + 1) p q).comap
        (ChainComplex.approxCycle C F (b - a + 1) p q).subtype := by
  let r₀ : ℤ := b - a + 1
  ext ⟨x, hx⟩
  rw [LinearMap.mem_ker, boundedApproxCycleToHomologyGraded, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.mem_comap, Submodule.coe_subtype]
  have hdx0 := d_eq_zero_of_mem_bounded_approxCycle C F hbot hpb hx
  change C.moduleCatKerHomologyClass (ChainComplex.next ℤ (p + q)) ⟨x, hdx0⟩ ∈
      ChainComplex.homologyFiltration C F (p - 1) (p + q) ↔
    x ∈ ChainComplex.approxDenom C F r₀ p q
  refine ⟨fun hmemH ↦ ?_, fun hxD ↦ ?_⟩
  · obtain ⟨y, hdy0, hy, hy_eq⟩ :=
      (ChainComplex.mem_homologyFiltration_iff C F (p - 1) (p + q) _).mp hmemH
    have hsub0 : C.moduleCatKerHomologyClass (ChainComplex.next ℤ (p + q))
        (⟨x, hdx0⟩ - ⟨y, hdy0⟩) = 0 := by
      rw [map_sub, hy_eq, sub_self]
    obtain ⟨⟨_, u, rfl⟩, hu_eq⟩ := (C.exact_inclusion_moduleCatKerHomologyClass
      (ChainComplex.next ℤ (p + q)) (ChainComplex.prev ℤ (p + q)) _).mp hsub0
    have hdu : (C.d (p + q + 1) (p + q)).hom u = x - y := congrArg Subtype.val hu_eq
    have hx_decomp : x = y + (C.d (p + q + 1) (p + q)).hom u := by
      rw [hdu]
      abel
    rw [hx_decomp, ChainComplex.approxDenom_def]
    have hdeg₁ : (p - 1) + (q + 1) = p + q := by lia
    let y' : C.X ((p - 1) + (q + 1)) := (C.XIsoOfEq hdeg₁).inv.hom y
    have hy'_mem : y' ∈ ChainComplex.approxCycle C F (r₀ - 1) (p - 1) (q + 1) := by
      rw [ChainComplex.mem_approxCycle_iff]
      refine ⟨xIsoOfEq_inv_mem_F C F hdeg₁ (p - 1) hy,
        d_xIsoOfEq_inv_mem_F C F hdeg₁ (by lia : (p - 1) + (q + 1) - 1 = p + q - 1) rfl ?_⟩
      rw [hdy0]
      exact Submodule.zero_mem _
    have hy_in : y ∈ (ChainComplex.approxCycle C F (r₀ - 1) (p - 1) (q + 1)).map
        (C.XIsoOfEq hdeg₁).hom.hom := by
      refine ⟨y', hy'_mem, ?_⟩
      change (C.XIsoOfEq hdeg₁).hom.hom ((C.XIsoOfEq hdeg₁).inv.hom y) = y
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
        LinearMap.id_apply]
    have hdeg₂ : (p + r₀ - 1) + (q - r₀ + 2) = p + q + 1 := by
      dsimp [r₀]
      lia
    have hb_le : b ≤ p + r₀ - 1 := by
      dsimp [r₀]
      lia
    let u' : C.X ((p + r₀ - 1) + (q - r₀ + 2)) := (C.XIsoOfEq hdeg₂).inv.hom u
    have hdu'_eq :
        (C.d ((p + r₀ - 1) + (q - r₀ + 2)) (p + q)).hom u' = (C.d (p + q + 1) (p + q)).hom u := by
      change ((C.XIsoOfEq hdeg₂).inv ≫ C.d _ (p + q)).hom u = _
      rw [HomologicalComplex.XIsoOfEq_inv_comp_d]
    have hxy : x - y ∈ F p (p + q) :=
      sub_mem hx.1 (ChainComplex.IsChainFiltration.mono (by lia : p - 1 ≤ p) (p + q) hy)
    have hu'_mem : u' ∈ ChainComplex.approxCycle C F (r₀ - 1) (p + r₀ - 1) (q - r₀ + 2) := by
      rw [ChainComplex.mem_approxCycle_iff]
      refine ⟨?_, ?_⟩
      · rw [filtration_eq_top_of_le C F htop hb_le]
        exact Submodule.mem_top
      · have hdeg₂_prev : (p + r₀ - 1) + (q - r₀ + 2) - 1 = p + q := by
          dsimp [r₀]
          lia
        refine d_xIsoOfEq_inv_mem_F C F hdeg₂ hdeg₂_prev
          (by lia : p + r₀ - 1 - (r₀ - 1) = p) ?_
        rwa [hdu]
    exact add_mem (Submodule.mem_sup_left hy_in)
      (Submodule.mem_sup_right ⟨u', hu'_mem, hdu'_eq⟩)
  · rw [ChainComplex.approxDenom_def] at hxD
    rcases Submodule.mem_sup.mp hxD with ⟨y, ⟨y', hy', rfl⟩, _, ⟨u', hu', rfl⟩, hsum⟩
    have hdeg₁ : (p - 1) + (q + 1) = p + q := by lia
    let y₀ : C.X (p + q) := (C.XIsoOfEq hdeg₁).hom.hom y'
    have hy'_pair := (ChainComplex.mem_approxCycle_iff C F).mp hy'
    have hbot_idx : (p - 1) - (r₀ - 1) ≤ a := by
      dsimp [r₀]
      lia
    have hdy'0 : (C.d ((p - 1) + (q + 1)) ((p - 1) + (q + 1) - 1)).hom y' = 0 := by
      have hm := hy'_pair.2
      rwa [filtration_eq_bot_of_le C F hbot hbot_idx _, Submodule.mem_bot] at hm
    have hy₀_mem : y₀ ∈ F (p - 1) (p + q) := xIsoOfEq_hom_mem_F C F hdeg₁ (p - 1) hy'_pair.1
    have hdy₀0 : (C.d (p + q) (p + q - 1)).hom y₀ = 0 :=
      d_xIsoOfEq_hom_eq_zero C hdeg₁ (by lia : (p - 1) + (q + 1) - 1 = p + q - 1) hdy'0
    have hdeg₂ : (p + r₀ - 1) + (q - r₀ + 2) = p + q + 1 := by
      dsimp [r₀]
      lia
    let u₀ : C.X (p + q + 1) := (C.XIsoOfEq hdeg₂).hom.hom u'
    have hdu₀ : (C.d (p + q + 1) (p + q)).hom u₀ =
        (C.d ((p + r₀ - 1) + (q - r₀ + 2)) (p + q)).hom u' := by
      change ((C.XIsoOfEq hdeg₂).hom ≫ C.d (p + q + 1) (p + q)).hom u' = _
      rw [HomologicalComplex.XIsoOfEq_hom_comp_d]
    rw [ChainComplex.mem_homologyFiltration_iff]
    refine ⟨y₀, hdy₀0, hy₀_mem, ?_⟩
    rw [← sub_eq_zero, ← map_sub]
    refine (C.exact_inclusion_moduleCatKerHomologyClass
      (ChainComplex.next ℤ (p + q)) (ChainComplex.prev ℤ (p + q)) _).mpr
      ⟨⟨-(C.d (p + q + 1) (p + q)).hom u₀, -u₀, map_neg _ _⟩, Subtype.ext ?_⟩
    change -(C.d (p + q + 1) (p + q)).hom u₀ = y₀ - x
    rw [hdu₀, ← hsum]
    change -((C.d _ (p + q)).hom u') = y₀ - (y₀ + (C.d _ (p + q)).hom u')
    abel

/-- **Bounded-Filtration Abutment Isomorphism**: when `F a = ⊥` and `F b = ⊤` in every degree,
page `r₀ = b - a + 1` satisfies `E^{b - a + 1}_{p, q} ≃ₗ[R] F_p H_{p+q}(C) / F_{p-1} H_{p+q}(C)`
for every `a < p ≤ b` (`\label{thm:qfg-spectral-page-finiteness}`). -/
noncomputable def boundedSpectralPageEquivHomologyGraded
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    {a b p q : ℤ} (hbot : ∀ n : ℤ, F a n = ⊥) (htop : ∀ n : ℤ, F b n = ⊤)
    (hap : a < p) (hpb : p ≤ b) :
    ChainComplex.spectralPage C F (b - a + 1) p q ≃ₗ[R]
      ChainComplex.homologyFiltration C F p (p + q) ⧸
        (ChainComplex.homologyFiltration C F (p - 1) (p + q)).comap
          (ChainComplex.homologyFiltration C F p (p + q)).subtype :=
  (Submodule.quotEquivOfEq _ _
      (ker_boundedApproxCycleToHomologyGraded C F p q hbot htop hap hpb)).symm.trans
    ((boundedApproxCycleToHomologyGraded C F p q hbot hpb).quotKerEquivOfSurjective
      (boundedApproxCycleToHomologyGraded_surjective C F p q hbot hpb))

/-- Action of `boundedSpectralPageEquivHomologyGraded` on quotient representatives
(`\label{thm:qfg-spectral-page-finiteness}`). -/
@[simp]
theorem boundedSpectralPageEquivHomologyGraded_mk
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    {a b p q : ℤ} (hbot : ∀ n : ℤ, F a n = ⊥) (htop : ∀ n : ℤ, F b n = ⊤)
    (hap : a < p) (hpb : p ≤ b) (x : ChainComplex.approxCycle C F (b - a + 1) p q) :
    boundedSpectralPageEquivHomologyGraded C F hbot htop hap hpb
      (ChainComplex.spectralPageMk C F (b - a + 1) p q x) =
      boundedApproxCycleToHomologyGraded C F p q hbot hpb x :=
  rfl

/-- **Bounded-Filtration Spectral Sequence Finiteness Theorem**: over a Noetherian commutative
ring `R`, if `F a n = ⊥` and `F b n = ⊤` (`a ≤ b`) for all `n` and `E^1_{p, m - p}` is finitely
generated for all `a < p ≤ b`, then `C.homology m` is finitely generated over `R`
(`\label{thm:qfg-spectral-page-finiteness}`). -/
theorem finite_homology_of_bounded_filtration [IsNoetherianRing R]
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C F]
    {a b : ℤ} (hab : a ≤ b)
    (hbot : ∀ n : ℤ, F a n = ⊥) (htop : ∀ n : ℤ, F b n = ⊤) (m : ℤ)
    (hfin : ∀ p : ℤ, a < p → p ≤ b →
      Module.Finite R (ChainComplex.spectralPage C F 1 p (m - p))) :
    Module.Finite R (C.homology m) := by
  refine finite_of_bounded_submodule_filtration
    (fun p ↦ ChainComplex.homologyFiltration C F p m)
    (fun hp ↦ ChainComplex.homologyFiltration_mono C F hp m)
    (a := a + 1) (b := b) (by lia)
    (by
      rw [show a + 1 - 1 = a by lia]
      exact homologyFiltration_eq_bot_of_eq_bot C F hbot m)
    (homologyFiltration_eq_top_of_eq_top C F htop m) ?_
  intro p hap1 hpb
  have hap : a < p := by lia
  have h1r : 1 ≤ b - a + 1 := by lia
  have hfin1 : Module.Finite R (ChainComplex.spectralPage C F 1 p (m - p)) := hfin p hap hpb
  have hfinr : Module.Finite R (ChainComplex.spectralPage C F (b - a + 1) p (m - p)) :=
    finite_spectralPage_of_le C F h1r p (m - p)
  exact Module.Finite.equiv
    ((boundedSpectralPageEquivHomologyGraded C F hbot htop hap hpb).trans
      (homologyGradedEquivOfAddEq C F (by lia : p + (m - p) = m)))

/-- Over `ℤ`, bounded-filtration `E^1` finiteness implies `AddGroup.FG (C.homology m)`
(`\label{thm:qfg-spectral-page-finiteness}`). -/
theorem addGroupFG_homology_of_bounded_filtration
    (C : ChainComplex (ModuleCat.{v} ℤ) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule ℤ (C.X n)) [ChainComplex.IsChainFiltration C F]
    {a b : ℤ} (hab : a ≤ b)
    (hbot : ∀ n : ℤ, F a n = ⊥) (htop : ∀ n : ℤ, F b n = ⊤) (m : ℤ)
    (hfg : ∀ p : ℤ, a < p → p ≤ b →
      AddGroup.FG (ChainComplex.spectralPage C F 1 p (m - p))) :
    AddGroup.FG (C.homology m) := by
  have hfin := finite_homology_of_bounded_filtration C F hab hbot htop m
    fun p hap hpb ↦ finite_int_iff_addGroupFG.mpr (hfg p hap hpb)
  exact finite_int_iff_addGroupFG.mp hfin

end SpectralSequenceFiniteness

/-! ### 3. Concrete filtered-complex witnesses over `ℤ` -/

section SpectralWitnesses

/-- Constant-carrier chain complex `X_n = ℤ` with identically zero differentials, having nontrivial
finitely generated homology `H_n ≅ ℤ` in every degree
(`\label{prop:qfg-spectral-witnesses-int}`). -/
def zeroDiffIntComplex : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.zero_comp

/-- Canonical step filtration `F_p = ⊥` for `p < 0` and `F_p = ⊤` for `p ≥ 0` on
`zeroDiffIntComplex` (`\label{prop:qfg-spectral-witnesses-int}`). -/
def zeroDiffIntFiltration (p n : ℤ) : Submodule ℤ (zeroDiffIntComplex.X n) :=
  if p < 0 then ⊥ else ⊤

scoped instance instIsChainFiltrationZeroDiffInt :
    ChainComplex.IsChainFiltration zeroDiffIntComplex zeroDiffIntFiltration where
  mono {_ _} _ _ := by
    dsimp [zeroDiffIntFiltration]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact bot_le
    · lia
    · exact le_rfl
  d_mem _ n m _ _ := by
    change ((0 : zeroDiffIntComplex.X n ⟶ zeroDiffIntComplex.X m)).hom _ ∈ _
    rw [ModuleCat.hom_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _

@[simp]
theorem zeroDiffIntFiltration_neg_one (n : ℤ) :
    zeroDiffIntFiltration (-1) n = ⊥ :=
  ite_eq_left_iff.mpr fun h ↦ absurd (by lia : (-1 : ℤ) < 0) h

@[simp]
theorem zeroDiffIntFiltration_zero (n : ℤ) :
    zeroDiffIntFiltration 0 n = ⊤ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (by lia)

private lemma nontrivial_zeroDiffIntComplex_homology_zero :
    Nontrivial (zeroDiffIntComplex.homology 0) := by
  let oneX : zeroDiffIntComplex.X 0 := (1 : ℤ)
  have hd0 : (zeroDiffIntComplex.d 0 (0 - 1)).hom oneX = 0 := rfl
  let cl := zeroDiffIntComplex.moduleCatKerHomologyClass (ChainComplex.next ℤ 0) ⟨oneX, hd0⟩
  refine ⟨cl, 0, fun hcl ↦ ?_⟩
  obtain ⟨⟨b, w, hw⟩, hb_eq⟩ := (zeroDiffIntComplex.exact_inclusion_moduleCatKerHomologyClass
    (ChainComplex.next ℤ 0) (ChainComplex.prev ℤ 0) ⟨oneX, hd0⟩).mp hcl
  have hdw0 : (zeroDiffIntComplex.d (0 + 1) 0).hom w = 0 := rfl
  have hb0 : b = 0 := hw.symm.trans hdw0
  have hb1 : b = oneX := congrArg Subtype.val hb_eq
  exact one_ne_zero (α := ℤ) (hb1.symm.trans hb0)

/-- Concrete spectral-sequence finiteness witnesses over `ℤ`: both `(unitStepChainComplex ℤ,
unitStepChainFiltration ℤ)` (with `E^1_{1, 0} ≠ 0` collapsing to `E^2_{1, 0} = 0`) and
`(zeroDiffIntComplex, zeroDiffIntFiltration)` (with nontrivial `H_0 ≅ ℤ`) satisfy all bounded
spectral-sequence finiteness hypotheses simultaneously
(`\label{prop:qfg-spectral-witnesses-int}`). -/
theorem witness_spectral_finiteness_int :
    Nontrivial
      (ChainComplex.spectralPage (ChainComplex.unitStepChainComplex ℤ)
        (ChainComplex.unitStepChainFiltration ℤ) 1 1 0) ∧
    Subsingleton
      (ChainComplex.spectralPage (ChainComplex.unitStepChainComplex ℤ)
        (ChainComplex.unitStepChainFiltration ℤ) 2 1 0) ∧
    (∀ m : ℤ, AddGroup.FG ((ChainComplex.unitStepChainComplex ℤ).homology m)) ∧
    Nontrivial (zeroDiffIntComplex.homology 0) ∧
    AddGroup.FG (zeroDiffIntComplex.homology 0) := by
  refine ⟨ChainComplex.nontrivial_spectralPage_unitStep_one ℤ,
    ChainComplex.subsingleton_spectralPage_unitStep_two ℤ,
    fun m ↦ ?_, nontrivial_zeroDiffIntComplex_homology_zero, ?_⟩
  · refine addGroupFG_homology_of_bounded_filtration
      (ChainComplex.unitStepChainComplex ℤ) (ChainComplex.unitStepChainFiltration ℤ)
      (a := -1) (b := 1) (by lia)
      (fun _ ↦ rfl)
      (fun _ ↦ rfl) m ?_
    intro p _ _
    have hfinX : Module.Finite ℤ ((ChainComplex.unitStepChainComplex ℤ).X (p + (m - p))) := by
      change Module.Finite ℤ ℤ
      infer_instance
    have hfinF : Module.Finite ℤ (ChainComplex.unitStepChainFiltration ℤ p (p + (m - p))) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    have hfinGrad : Module.Finite ℤ
        ((ChainComplex.filtrationGradedComplex (ChainComplex.unitStepChainComplex ℤ)
          (ChainComplex.unitStepChainFiltration ℤ) p).X (p + (m - p))) :=
      Module.Finite.quotient ℤ _
    exact finite_int_iff_addGroupFG.mp (finite_spectralPage_one_of_finite_graded
      (ChainComplex.unitStepChainComplex ℤ) (ChainComplex.unitStepChainFiltration ℤ) p (m - p))
  · refine addGroupFG_homology_of_bounded_filtration
      zeroDiffIntComplex zeroDiffIntFiltration
      (a := -1) (b := 0) (by lia)
      zeroDiffIntFiltration_neg_one zeroDiffIntFiltration_zero 0 ?_
    intro p _ _
    have hfinX : Module.Finite ℤ (zeroDiffIntComplex.X (p + (0 - p))) := by
      change Module.Finite ℤ ℤ
      infer_instance
    have hfinF : Module.Finite ℤ (zeroDiffIntFiltration p (p + (0 - p))) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    have hfinGrad : Module.Finite ℤ
        ((ChainComplex.filtrationGradedComplex zeroDiffIntComplex
          zeroDiffIntFiltration p).X (p + (0 - p))) :=
      Module.Finite.quotient ℤ _
    exact finite_int_iff_addGroupFG.mp
      (finite_spectralPage_one_of_finite_graded zeroDiffIntComplex zeroDiffIntFiltration p (0 - p))

end SpectralWitnesses

end NumberTheory.KTheory.QuillenFiniteGeneration
