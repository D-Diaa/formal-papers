module

public import PaperLib.AlgebraicGeometry.HolonomicDModule.DiffOpFiltered
public import PaperLib.AlgebraicGeometry.PerverseSheaves.HolonomicDModule.GabberBernsteinCore.ReesMicrolocalization
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Graded
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.RingTheory.LocalRing.CoefficientField

/-!
# Microlocal Root Extensions and Truncated Quotients

This module develops the algebraic machinery for Gabber's microlocal root-extension and
trace-obstruction argument over the microlocal completion
`PaperLib.Algebra.Filtration.ReesMicroCompletion` and associated modules
`PaperLib.Algebra.Filtration.ReesModuleMicroCompletion` under standard Lean axioms.

Given an almost commutative `ℚ`-filtered algebra `A` with commutator degree `d` and a prime ideal
`𝔭` of `AssociatedGraded F` with localization `P_p = Localization.AtPrime 𝔭`, we construct the
central `L`-th root extension `S_ext := R̂[X] / (X ^ L - t̂)`, the filtered `S_ext`-module `M'`
supporting the shift root `u`, and the commutative truncated local quotient `S_ext / J_K`
(`K + 1 = d * (L' + 1)`) admitting a Cohen residue-field section.

## Main definitions
- `PaperLib.Algebra.Filtration.microExtIdeal`, `PaperLib.Algebra.Filtration.MicroExtRing`,
  `PaperLib.Algebra.Filtration.microExtMk`, `PaperLib.Algebra.Filtration.microExtIncl`,
  `PaperLib.Algebra.Filtration.microExtParam`: central `L`-th root extension `R̂[X] / (X ^ L - t̂)`.
- `PaperLib.Algebra.Filtration.microFilteredSubmodule`,
  `PaperLib.Algebra.Filtration.MicroExtMod`, `PaperLib.Algebra.Filtration.microExtShift`,
  `PaperLib.Algebra.Filtration.microExtModEndHom`: filtered `MicroExtRing`-module `M'` with
  shift action by `u`.
- `PaperLib.Algebra.Filtration.microQuotIdeal`, `PaperLib.Algebra.Filtration.MicroQuotRing`,
  `PaperLib.Algebra.Filtration.microQuotCommRing`, `PaperLib.Algebra.Filtration.microQuotMk`,
  `PaperLib.Algebra.Filtration.microQuotModule`, `PaperLib.Algebra.Filtration.MicroQuotSection`:
  commutative truncated local quotient and Cohen residue-field section.

## Main results
- `PaperLib.Algebra.Filtration.exists_commutator_eq_microExtParam_pow_mul`: commutator
  divisibility by `u ^ (d * L)` in `MicroExtRing`.
- `PaperLib.Algebra.Filtration.microExtParam_smul_eq_zero_iff`,
  `PaperLib.Algebra.Filtration.exists_microExtParam_pow_smul_eq_of_mem_comap_pow`: regularity
  of `u` and lifting of `𝔫 ^ k` across `u ^ k` on `MicroExtMod`.
- `PaperLib.Algebra.Filtration.microQuotIdeal_isTwoSided`,
  `PaperLib.Algebra.Filtration.exists_microQuot_section`: existence of the Cohen residue-field
  section on `MicroQuotRing`.
- `PaperLib.Algebra.Filtration.exists_lift_microOp`,
  `PaperLib.Algebra.Filtration.microGradedQuot_finite`: approximate `S_ext`-linear operator
  lifting and finite-dimensionality of the graded pieces of `(gr^Γ M)_𝔭`.

## References
* O. Gabber, *The integrability of the characteristic variety*, Amer. J. Math. **103** (1981),
  445–468.
* O. Gabber and D. Kaledin, *Gabber's proof of the integrability of the characteristic variety*
  (simplified trace-obstruction formulation).
* J.-E. Björk, *Rings of Differential Operators*, North-Holland Math. Library **21**,
  North-Holland, 1979.
* I. S. Cohen, *On the structure and ideal theory of complete local rings*, Trans. Amer. Math.
  Soc. **59** (1946), 54–106.
-/

open Algebra.Filtration

namespace PaperLib.Algebra.Filtration

section Helpers

public section

/-- Quotient module structure on `V` by a two-sided ideal `I` annihilating `V`. -/
@[expose, instance_reducible]
def moduleQuotientOfLeAnnihilator {A V : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided]
    [AddCommGroup V] [Module A V] (hI : I ≤ Module.annihilator A V) : Module (A ⧸ I) V :=
  Module.compHom V <| Ideal.Quotient.lift I (Module.toAddMonoidEnd A V) fun _ ha ↦
    AddMonoidHom.ext fun v ↦ (Module.mem_annihilator.mp (hI ha)) v

/-- Definitional unfolding lemma for `moduleQuotientOfLeAnnihilator`. -/
theorem moduleQuotientOfLeAnnihilator_smul {A V : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided]
    [AddCommGroup V] [Module A V] (hI : I ≤ Module.annihilator A V) (a : A) (v : V) :
    let _ := moduleQuotientOfLeAnnihilator I hI
    (Ideal.Quotient.mk I a) • v = a • v := rfl

end

private theorem isAdicComplete_of_pow_eq_bot {C : Type*} [CommRing C] {𝔪 : Ideal C}
    {N : ℕ} (hN : 𝔪 ^ N = ⊥) : IsAdicComplete 𝔪 C :=
  IsAdicComplete.mk (toIsHausdorff := IsHausdorff.mk fun _ hx ↦ by
    have hxn := SModEq.zero.mp (hx N); rw [hN, Submodule.bot_smul,
      Submodule.mem_bot] at hxn; exact hxn)
    (toIsPrecomplete := IsPrecomplete.mk fun f hf ↦ ⟨f N, fun n ↦ by
      rcases le_total n N with hn | hn
      · exact hf hn
      · have hfn : f N ≡ f n [SMOD 𝔪 ^ N • (⊤ : Submodule C C)] := hf hn
        rw [hN, Submodule.bot_smul, SModEq.def, Submodule.Quotient.eq, Submodule.mem_bot,
          sub_eq_zero] at hfn; rw [← hfn]⟩)

private theorem isLocalRing_of_isMaximal_pow_eq_bot {C : Type*} [CommRing C] {𝔪 : Ideal C}
    (hmax : 𝔪.IsMaximal) {N : ℕ} (hN : 𝔪 ^ N = ⊥) : IsLocalRing C :=
  IsLocalRing.of_unique_max_ideal ⟨𝔪, hmax, fun _ hM ↦ let _ := hM.isPrime
    (hmax.eq_of_le hM.ne_top (Ideal.IsPrime.le_of_pow_le (hN ▸ bot_le))).symm⟩

private theorem ideal_smul_ideal_smul {A V : Type*} [Semiring A] [AddCommMonoid V] [Module A V]
    (I J : Ideal A) (N : Submodule A V) : I • (J • N) = (I * J) • N :=
  le_antisymm (Submodule.smul_le.mpr fun r hr _ hy ↦ Submodule.smul_induction_on
    (p := fun y ↦ r • y ∈ (I * J) • N) hy (fun _ hs _ hn ↦ by
      rw [← mul_smul]; exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr hs) hn)
    fun _ _ hx hy ↦ by rw [smul_add]; exact Submodule.add_mem _ hx hy)
    (Submodule.smul_le.mpr fun _ hx n hn ↦ Submodule.mul_induction_on
      (C := fun x ↦ x • n ∈ I • (J • N)) hx (fun _ ha _ hb ↦ by
        rw [mul_smul]; exact Submodule.smul_mem_smul ha (Submodule.smul_mem_smul hb hn))
      fun _ _ hx' hy' ↦ by rw [add_smul]; exact Submodule.add_mem _ hx' hy')

private theorem exists_mem_comap_pow_of_mem_pow {A B : Type*} [Ring A] [CommRing B]
    {f : A →+* B} (hf : Function.Surjective f) (I : Ideal B) :
    ∀ (k : ℕ) {b : B}, b ∈ I ^ k → ∃ a ∈ (Ideal.comap f I) ^ k, f a = b
  | 0, b, _ => let ⟨a, ha⟩ := hf b
    ⟨a, by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, ha⟩
  | k + 1, _, hb => by
    rw [Submodule.pow_succ] at hb
    refine Submodule.mul_induction_on hb (fun r hr s hs ↦ ?_) fun _ _ ⟨a, ha, hae⟩ ⟨c, hc, hce⟩ ↦
      ⟨a + c, Submodule.add_mem _ ha hc, by rw [map_add, hae, hce]⟩
    rcases hf s with ⟨c, hc⟩; rcases exists_mem_comap_pow_of_mem_pow hf I k hr with ⟨a, ha, rfl⟩
    refine ⟨a * c, ?_, by rw [map_mul, hc]⟩; rw [Submodule.pow_succ]
    exact Ideal.mul_mem_mul ha (by simpa only [Ideal.mem_comap, hc] using hs)

private theorem map_mem_pow_of_mem_comap_pow {A B : Type*} [Ring A] [CommRing B]
    (f : A →+* B) (I : Ideal B) : ∀ (k : ℕ) {a : A}, a ∈ (Ideal.comap f I) ^ k → f a ∈ I ^ k
  | 0, _, _ => by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | k + 1, _, ha => by
    rw [Submodule.pow_succ (Ideal.comap f I)] at ha
    refine Submodule.mul_induction_on ha (fun r hr _ hs ↦ ?_)
      fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy
    rw [map_mul, Submodule.pow_succ I]
    exact Ideal.mul_mem_mul (map_mem_pow_of_mem_comap_pow f I k hr) hs

private theorem ideal_pow_succ_left {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided] (n : ℕ) :
    I ^ (n + 1) = I * I ^ n :=
  Nat.rec (by rw [Submodule.pow_zero, Submodule.pow_succ, Submodule.pow_zero,
    Ideal.one_eq_top, Ideal.top_mul, Ideal.mul_top])
    (fun _ ih ↦ by rw [Submodule.pow_succ, ih, mul_assoc, ← Submodule.pow_succ, ih]) n

private theorem mem_span_singleton_left {A : Type*} [Ring A] {t r : A}
    (hr : r ∈ Ideal.span ({t} : Set A)) : ∃ s : A, r = s * t :=
  Submodule.span_induction
    (fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact ⟨1, (one_mul t).symm⟩)
    ⟨0, (zero_mul t).symm⟩ (fun _ _ _ _ ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ ↦ ⟨s₁ + s₂, by rw [h₁, h₂, add_mul]⟩)
    (fun c _ _ ⟨s, hs⟩ ↦ ⟨c * s, by rw [smul_eq_mul, hs, mul_assoc]⟩) hr

end Helpers

section RootExtension

variable {R A : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] [IsAlmostCommutative F]

public section

/-- Ideal `⟨X ^ L - C t̂⟩` inside `R̂[X]` defining the central root extension `MicroExtRing`. -/
@[expose] noncomputable def microExtIdeal (S : Submonoid (AssociatedGraded F)) (L : ℕ) :
    Ideal (Polynomial (ReesMicroCompletion F S)) :=
  Ideal.span {Polynomial.X ^ L - Polynomial.C (microParam F S)}

/-- Definitional unfolding of `microExtIdeal`. -/
theorem microExtIdeal_def (S : Submonoid (AssociatedGraded F)) (L : ℕ) :
    microExtIdeal F S L = Ideal.span {Polynomial.X ^ L - Polynomial.C (microParam F S)} := rfl

end

private theorem commute_C_microParam (S : Submonoid (AssociatedGraded F))
    (p : Polynomial (ReesMicroCompletion F S)) :
    Polynomial.C (microParam F S) * p = p * Polynomial.C (microParam F S) :=
  Polynomial.induction_on' p (fun _ _ hp hq ↦ by rw [mul_add, add_mul, hp, hq]) fun _ a ↦ by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_mul,
      (Subring.mem_center_iff.mp (microParam_mem_center F S) a).symm, Polynomial.C_mul,
      mul_assoc, ← Polynomial.X_pow_mul, ← mul_assoc]

public section

/-- Two-sidedness of the central root extension ideal `microExtIdeal F S L`. -/
instance instIsTwoSidedMicroExtIdeal (S : Submonoid (AssociatedGraded F)) (L : ℕ) :
    (microExtIdeal F S L).IsTwoSided := by
  refine Ideal.IsTwoSided.mk fun {a} b ha ↦ ?_; dsimp only [microExtIdeal] at ha ⊢
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp only [zero_mul, Submodule.zero_mem])
    (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
    (fun r _ _ hx ↦ by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r hx) ha
  rcases Set.mem_singleton_iff.mp hx with rfl
  rw [show (Polynomial.X ^ L - Polynomial.C (microParam F S)) * b =
    b * (Polynomial.X ^ L - Polynomial.C (microParam F S)) by
      rw [sub_mul, mul_sub, Polynomial.X_pow_mul, commute_C_microParam]]
  exact Ideal.mul_mem_left _ b (Ideal.subset_span rfl)

/-- Central `L`-th root extension `S_ext := R̂[X] / (X^L - t̂)`. -/
noncomputable abbrev MicroExtRing (S : Submonoid (AssociatedGraded F)) (L : ℕ) :
    Type _ :=
  Polynomial (ReesMicroCompletion F S) ⧸ microExtIdeal F S L

/-- Quotient `R`-algebra homomorphism `R̂[X] →ₐ[R] MicroExtRing F S L`. -/
@[expose] noncomputable def microExtMk (S : Submonoid (AssociatedGraded F)) (L : ℕ) :
    Polynomial (ReesMicroCompletion F S) →ₐ[R] MicroExtRing F S L :=
  Ideal.Quotient.mkₐ R (microExtIdeal F S L)

/-- Canonical `R`-algebra inclusion `R̂ →ₐ[R] MicroExtRing F S L`. -/
@[expose] noncomputable def microExtIncl (S : Submonoid (AssociatedGraded F)) (L : ℕ) :
    ReesMicroCompletion F S →ₐ[R] MicroExtRing F S L :=
  (microExtMk F S L).comp Polynomial.CAlgHom

/-- Distinguished central `L`-th root element `u = X mod (X^L - t̂)` of `MicroExtRing F S L`. -/
@[expose] noncomputable def microExtParam (S : Submonoid (AssociatedGraded F)) (L : ℕ) :
    MicroExtRing F S L :=
  microExtMk F S L Polynomial.X

/-- Definitional unfolding of `microExtMk`. -/
theorem microExtMk_def (S : Submonoid (AssociatedGraded F)) (L : ℕ) :
    microExtMk (R := R) F S L = Ideal.Quotient.mkₐ R (microExtIdeal F S L) := rfl

/-- Definitional unfolding of `microExtIncl`. -/
theorem microExtIncl_def (S : Submonoid (AssociatedGraded F)) (L : ℕ) :
    microExtIncl (R := R) F S L = (microExtMk F S L).comp Polynomial.CAlgHom := rfl

/-- Definitional unfolding of `microExtParam`. -/
theorem microExtParam_def (S : Submonoid (AssociatedGraded F)) (L : ℕ) :
    microExtParam (R := R) F S L = microExtMk F S L Polynomial.X := rfl

/-- Surjectivity of `microExtMk F S L`. -/
theorem microExtMk_surjective (S : Submonoid (AssociatedGraded F)) (L : ℕ) :
    Function.Surjective (microExtMk (R := R) F S L) :=
  Ideal.Quotient.mk_surjective

/-- The root parameter `microExtParam F S L` lies in the center of `MicroExtRing F S L`. -/
theorem microExtParam_mem_center (S : Submonoid (AssociatedGraded F)) (L : ℕ) :
    microExtParam (R := R) F S L ∈ Subring.center (MicroExtRing F S L) := by
  rw [Subring.mem_center_iff]; intro y; obtain ⟨p, rfl⟩ := microExtMk_surjective F S L y
  dsimp only [microExtParam]; rw [← map_mul, ← map_mul, (Polynomial.commute_X p).symm.eq]

/-- `u ^ L = ι_ext(t̂)` inside `MicroExtRing F S L`. -/
theorem microExtParam_pow (S : Submonoid (AssociatedGraded F)) (L : ℕ) :
    microExtParam (R := R) F S L ^ L = microExtIncl F S L (microParam F S) := by
  dsimp only [microExtParam, microExtIncl, AlgHom.comp_apply, Polynomial.CAlgHom_apply]
  rw [← map_pow]; apply sub_eq_zero.mp; rw [← map_sub]
  change Ideal.Quotient.mk (microExtIdeal F S L)
    (Polynomial.X ^ L - Polynomial.C (microParam F S)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl

/-- Every commutator in `MicroExtRing F S L` is divisible by `u ^ (d * L)`. -/
theorem exists_commutator_eq_microExtParam_pow_mul {d : ℕ}
    (hd : HasCommutatorDegree F d) (S : Submonoid (AssociatedGraded F)) (L : ℕ)
    (a b : MicroExtRing F S L) :
    ∃ w : MicroExtRing F S L, a * b - b * a = microExtParam F S L ^ (d * L) * w := by
  obtain ⟨p, rfl⟩ := microExtMk_surjective F S L a; obtain ⟨q, rfl⟩ := microExtMk_surjective F S L b
  suffices h : ∀ p q : Polynomial (ReesMicroCompletion F S), ∃ w : MicroExtRing F S L,
      microExtMk F S L p * microExtMk F S L q - microExtMk F S L q * microExtMk F S L p =
        microExtParam F S L ^ (d * L) * w from h p q
  intro p; induction p using Polynomial.induction_on' with
  | add _ _ hp₁ hp₂ =>
    intro q; obtain ⟨w₁, hw₁⟩ := hp₁ q; obtain ⟨w₂, hw₂⟩ := hp₂ q
    exact ⟨w₁ + w₂, by rw [map_add, add_mul, mul_add, add_sub_add_comm, hw₁, hw₂, mul_add]⟩
  | monomial n x =>
    intro q; induction q using Polynomial.induction_on' with
    | add _ _ hq₁ hq₂ =>
      obtain ⟨w₁, hw₁⟩ := hq₁; obtain ⟨w₂, hw₂⟩ := hq₂
      exact ⟨w₁ + w₂, by rw [map_add, mul_add, add_mul, add_sub_add_comm, hw₁, hw₂, mul_add]⟩
    | monomial m y =>
      obtain ⟨z, hz, _⟩ := exists_commutator_eq_microParam_pow_mul hd S x y
      refine ⟨microExtIncl F S L z * microExtParam F S L ^ (n + m), ?_⟩
      have hcomm_mon : Polynomial.monomial n x * Polynomial.monomial m y -
          Polynomial.monomial m y * Polynomial.monomial n x =
          Polynomial.C (x * y - y * x) * Polynomial.X ^ (n + m) := by
        rw [Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, add_comm m n,
          ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, ← sub_mul,
          map_sub]
      rw [← map_mul, ← map_mul, ← map_sub, hcomm_mon, map_mul, map_pow]
      change microExtIncl F S L (x * y - y * x) * microExtParam F S L ^ (n + m) = _
      rw [hz, map_mul, map_pow, ← microExtParam_pow F S L, ← pow_mul, mul_comm L d, mul_assoc]

end

section ModuleExt

variable {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  (Γ : ℕ → Submodule R M) [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
  (𝔭 : Ideal (AssociatedGraded F)) [𝔭.IsPrime]

public section

/-- Filtration `F_i M̂ := (𝔫 ^ i • ⊤) ⊔ (span {t̂} • ⊤)` on `ReesModuleMicroCompletion F Γ S`. -/
@[expose] noncomputable def microFilteredSubmodule (i : ℕ) :
    Submodule (ReesMicroCompletion F 𝔭.primeCompl)
      (ReesModuleMicroCompletion F Γ 𝔭.primeCompl) :=
  let S := 𝔭.primeCompl
  let 𝔫 := Ideal.comap (microModParamHom F S).toRingHom
    (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭))
  (𝔫 ^ i • (⊤ : Submodule (ReesMicroCompletion F S) (ReesModuleMicroCompletion F Γ S))) ⊔
    (Ideal.span ({microParam F S} : Set (ReesMicroCompletion F S)) •
      (⊤ : Submodule (ReesMicroCompletion F S) (ReesModuleMicroCompletion F Γ S)))

/-- Definitional unfolding of `microFilteredSubmodule`. -/
theorem microFilteredSubmodule_def (i : ℕ) :
    microFilteredSubmodule F Γ 𝔭 i =
      let S := 𝔭.primeCompl
      let 𝔫 := Ideal.comap (microModParamHom F S).toRingHom
        (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭))
      (𝔫 ^ i • (⊤ : Submodule (ReesMicroCompletion F S) (ReesModuleMicroCompletion F Γ S))) ⊔
        (Ideal.span ({microParam F S} : Set (ReesMicroCompletion F S)) •
          (⊤ : Submodule (ReesMicroCompletion F S) (ReesModuleMicroCompletion F Γ S))) := rfl

/-- At degree `0`, `microFilteredSubmodule` is `⊤`. -/
@[simp] theorem microFilteredSubmodule_zero : microFilteredSubmodule F Γ 𝔭 0 = ⊤ := by
  dsimp only [microFilteredSubmodule]; refine le_antisymm le_top fun m _ ↦ ?_
  rw [Submodule.pow_zero, Ideal.one_eq_top, ← one_smul (ReesMicroCompletion F 𝔭.primeCompl) m]
  exact Submodule.mem_sup_left (Submodule.smul_mem_smul Submodule.mem_top Submodule.mem_top)

/-- `microFilteredSubmodule` is antitone in the filtration index. -/
theorem microFilteredSubmodule_antitone : Antitone (microFilteredSubmodule F Γ 𝔭) :=
  fun _ _ hij ↦ sup_le_sup_right (Submodule.smul_mono (Ideal.pow_le_pow_right hij) le_rfl) _

/-- `t̂ • m` lies in every step of `microFilteredSubmodule`. -/
theorem microParam_smul_mem_microFilteredSubmodule (i : ℕ)
    (m : ReesModuleMicroCompletion F Γ 𝔭.primeCompl) :
    microParam F 𝔭.primeCompl • m ∈ microFilteredSubmodule F Γ 𝔭 i :=
  Submodule.mem_sup_right (Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top)

/-- Multiplying by an element reducing into the maximal ideal shifts `microFilteredSubmodule`
by `1`. -/
theorem smul_mem_microFilteredSubmodule_succ {a : ReesMicroCompletion F 𝔭.primeCompl}
    (ha : microModParamHom F 𝔭.primeCompl a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭))
    {i : ℕ} {m : ReesModuleMicroCompletion F Γ 𝔭.primeCompl}
    (hm : m ∈ microFilteredSubmodule F Γ 𝔭 i) :
    a • m ∈ microFilteredSubmodule F Γ 𝔭 (i + 1) := by
  dsimp only [microFilteredSubmodule] at hm ⊢; rw [Submodule.mem_sup] at hm
  rcases hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩; rw [smul_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · rw [ideal_pow_succ_left, ← ideal_smul_ideal_smul]; exact Submodule.smul_mem_smul ha hm₁
  · refine Submodule.smul_induction_on hm₂ (fun r hr _ _ ↦ by
        rcases mem_span_singleton_left hr with ⟨s, rfl⟩
        rw [← mul_smul, ← mul_assoc, Subring.mem_center_iff.mp (microParam_mem_center F _)
          (a * s), mul_smul]
        exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top)
      fun _ _ hx hy ↦ by rw [smul_add]; exact Submodule.add_mem _ hx hy

/-- If `𝔪 ^ L` annihilates `E`, every element of `microFilteredSubmodule F Γ 𝔭 L` is `t̂ • y`. -/
theorem exists_microParam_smul_eq_of_mem_microFilteredSubmodule_L {L : ℕ}
    (hL : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ L ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    {m : ReesModuleMicroCompletion F Γ 𝔭.primeCompl}
    (hm : m ∈ microFilteredSubmodule F Γ 𝔭 L) :
    ∃ y : ReesModuleMicroCompletion F Γ 𝔭.primeCompl, m = microParam F 𝔭.primeCompl • y := by
  rw [← microModuleModParamHom_eq_zero_iff]
  dsimp only [microFilteredSubmodule] at hm; rw [Submodule.mem_sup] at hm
  rcases hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩; rw [map_add]
  have h1 : microModuleModParamHom F Γ 𝔭.primeCompl m₁ = 0 := Submodule.smul_induction_on hm₁
    (fun r hr _ _ ↦ by rw [microModuleModParamHom_smul]; exact (Module.mem_annihilator.mp
      (hL (map_mem_pow_of_mem_comap_pow (microModParamHom F 𝔭.primeCompl).toRingHom _ L hr))) _)
    fun _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero]
  have h2 : microModuleModParamHom F Γ 𝔭.primeCompl m₂ = 0 := Submodule.smul_induction_on hm₂
    (fun r hr _ _ ↦ by
      rcases mem_span_singleton_left hr with ⟨_, rfl⟩
      rw [microModuleModParamHom_smul, map_mul, (microModParamHom_eq_zero_iff F 𝔭.primeCompl _).mpr
        ⟨1, (mul_one _).symm⟩, mul_zero, zero_smul])
    fun _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero]
  rw [h1, h2, add_zero]

/-- Characterization of membership in `microFilteredSubmodule F Γ 𝔭 k` modulo `t̂`. -/
theorem mem_microFilteredSubmodule_iff (k : ℕ)
    (m : ReesModuleMicroCompletion F Γ 𝔭.primeCompl) :
    m ∈ microFilteredSubmodule F Γ 𝔭 k ↔ microModuleModParamHom F Γ 𝔭.primeCompl m ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ k •
        (⊤ : Submodule (Localization.AtPrime 𝔭)
          (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ))) := by
  let S := 𝔭.primeCompl; let P_p := Localization.AtPrime 𝔭
  let 𝔪 := IsLocalRing.maximalIdeal P_p; let σ_R := microModParamHom F S
  let 𝔫 := Ideal.comap σ_R.toRingHom 𝔪; let E := LocalizedModule S (AssociatedGradedModule Γ)
  let σ_M := microModuleModParamHom F Γ S; refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · dsimp only [microFilteredSubmodule] at hm; rw [Submodule.mem_sup] at hm
    rcases hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩; rw [map_add]
    have h1 : σ_M m₁ ∈ 𝔪 ^ k • (⊤ : Submodule P_p E) := Submodule.smul_induction_on
      (p := fun x ↦ σ_M x ∈ 𝔪 ^ k • (⊤ : Submodule P_p E)) hm₁
      (fun r hr _ _ ↦ by
        rw [microModuleModParamHom_smul]; exact Submodule.smul_mem_smul
          (map_mem_pow_of_mem_comap_pow σ_R.toRingHom 𝔪 k hr) Submodule.mem_top)
      fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy
    have h2 : σ_M m₂ = 0 := Submodule.smul_induction_on (p := fun x ↦ σ_M x = 0) hm₂
      (fun r hr _ _ ↦ by
        rcases mem_span_singleton_left hr with ⟨_, rfl⟩; rw [microModuleModParamHom_smul, map_mul,
          (microModParamHom_eq_zero_iff F S _).mpr ⟨1, (mul_one _).symm⟩, mul_zero, zero_smul])
      fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero]
    rw [h2, add_zero]; exact h1
  · have hlft : ∀ e ∈ 𝔪 ^ k • (⊤ : Submodule P_p E), ∃ m₁ ∈ 𝔫 ^ k •
        (⊤ : Submodule (ReesMicroCompletion F S) (ReesModuleMicroCompletion F Γ S)),
          σ_M m₁ = e := fun e he ↦ Submodule.smul_induction_on he (fun b hb e' _ ↦ by
        obtain ⟨a, ha, rfl⟩ := exists_mem_comap_pow_of_mem_pow
          (microModParamHom_surjective F S) 𝔪 k hb
        obtain ⟨y, rfl⟩ := microModuleModParamHom_surjective F Γ S e'
        exact ⟨a • y, Submodule.smul_mem_smul ha Submodule.mem_top,
          microModuleModParamHom_smul F Γ S a y⟩)
      fun _ _ ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩ ↦
        ⟨x₁ + x₂, Submodule.add_mem _ hx₁ hx₂, by rw [map_add, h₁, h₂]⟩
    obtain ⟨m₁, hm₁, hm₁_eq⟩ := hlft (σ_M m) hm
    obtain ⟨y, hy⟩ := (microModuleModParamHom_eq_zero_iff F Γ S (m - m₁)).mp
      (add_right_cancel (b := σ_M m₁) (by rw [← map_add, sub_add_cancel, zero_add, hm₁_eq]))
    rw [show m = m₁ + microParam F S • y by rw [← hy]; abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hm₁) (Submodule.mem_sup_right
      (Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top))

/-- Filtered `S_ext`-submodule `M' := { v : Fin (L' + 1) → M̂ // ∀ i, v i ∈ F_{L' - i} M̂ }`. -/
structure MicroExtMod (L' : ℕ) where
  /-- Coordinate tuple `Fin (L' + 1) → M̂`. -/
  val : Fin (L' + 1) → ReesModuleMicroCompletion F Γ 𝔭.primeCompl
  /-- Filtration bound `val i ∈ F_{L' - i} M̂`. -/
  prop : ∀ i : Fin (L' + 1), val i ∈ microFilteredSubmodule F Γ 𝔭 (L' - i.1)

/-- Extensionality for `MicroExtMod`. -/
@[ext] theorem MicroExtMod.ext {L' : ℕ} {u v : MicroExtMod F Γ 𝔭 L'}
    (h : u.val = v.val) : u = v := by cases u; cases v; congr

noncomputable instance instAddCommGroupMicroExtMod (L' : ℕ) :
    AddCommGroup (MicroExtMod F Γ 𝔭 L') where
  add u v := ⟨u.val + v.val, fun i ↦ Submodule.add_mem _ (u.prop i) (v.prop i)⟩
  zero := ⟨0, fun _ ↦ Submodule.zero_mem _⟩
  neg u := ⟨-u.val, fun i ↦ Submodule.neg_mem _ (u.prop i)⟩
  sub u v := ⟨u.val - v.val, fun i ↦ Submodule.sub_mem _ (u.prop i) (v.prop i)⟩
  nsmul n u := ⟨n • u.val, fun i ↦ nsmul_mem (u.prop i) n⟩
  zsmul z u := ⟨z • u.val, fun i ↦ zsmul_mem (u.prop i) z⟩
  nsmul_zero u := MicroExtMod.ext F Γ 𝔭 (zero_smul ℕ u.val)
  nsmul_succ n u := MicroExtMod.ext F Γ 𝔭 (succ_nsmul u.val n)
  zsmul_zero' u := MicroExtMod.ext F Γ 𝔭 (zero_smul ℤ u.val)
  zsmul_succ' n u := MicroExtMod.ext F Γ 𝔭
    ((inferInstance : AddCommGroup (Fin (L' + 1) → _)).zsmul_succ' n u.val)
  zsmul_neg' n u := MicroExtMod.ext F Γ 𝔭
    ((inferInstance : AddCommGroup (Fin (L' + 1) → _)).zsmul_neg' n u.val)
  add_assoc u v w := MicroExtMod.ext F Γ 𝔭 (add_assoc u.val v.val w.val)
  zero_add u := MicroExtMod.ext F Γ 𝔭 (zero_add u.val)
  add_zero u := MicroExtMod.ext F Γ 𝔭 (add_zero u.val)
  neg_add_cancel u := MicroExtMod.ext F Γ 𝔭 (neg_add_cancel u.val)
  add_comm u v := MicroExtMod.ext F Γ 𝔭 (add_comm u.val v.val)
  sub_eq_add_neg u v := MicroExtMod.ext F Γ 𝔭 (sub_eq_add_neg u.val v.val)

noncomputable instance instModuleReesMicroExtMod (L' : ℕ) :
    Module (ReesMicroCompletion F 𝔭.primeCompl) (MicroExtMod F Γ 𝔭 L') where
  smul a v := ⟨a • v.val, fun i ↦ Submodule.smul_mem _ a (v.prop i)⟩
  one_smul v := MicroExtMod.ext F Γ 𝔭 (one_smul _ v.val)
  smul_zero a := MicroExtMod.ext F Γ 𝔭 (smul_zero a)
  mul_smul a b v := MicroExtMod.ext F Γ 𝔭 (mul_smul a b v.val)
  smul_add a u v := MicroExtMod.ext F Γ 𝔭 (smul_add a u.val v.val)
  add_smul a b v := MicroExtMod.ext F Γ 𝔭 (add_smul a b v.val)
  zero_smul v := MicroExtMod.ext F Γ 𝔭 (zero_smul _ v.val)

/-- Coordinate projection of `0` in `MicroExtMod`. -/
@[simp] theorem MicroExtMod.val_zero {L' : ℕ} : (0 : MicroExtMod F Γ 𝔭 L').val = 0 := rfl

/-- Coordinate projection of `u + v` in `MicroExtMod`. -/
@[simp] theorem MicroExtMod.val_add {L' : ℕ} (u v : MicroExtMod F Γ 𝔭 L') :
    (u + v).val = u.val + v.val := rfl

/-- Coordinate projection of `a • v` in `MicroExtMod`. -/
@[simp] theorem MicroExtMod.val_smul {L' : ℕ} (a : ReesMicroCompletion F 𝔭.primeCompl)
    (v : MicroExtMod F Γ 𝔭 L') : (a • v).val = a • v.val := rfl

noncomputable instance instModuleRMicroExtMod (L' : ℕ) :
    Module R (MicroExtMod F Γ 𝔭 L') :=
  Module.compHom (MicroExtMod F Γ 𝔭 L') (algebraMap R (ReesMicroCompletion F 𝔭.primeCompl))

instance instIsScalarTowerMicroExtMod (L' : ℕ) :
    IsScalarTower R (ReesMicroCompletion F 𝔭.primeCompl) (MicroExtMod F Γ 𝔭 L') :=
  ⟨fun r a v ↦ by
    change (r • a) • v = algebraMap R (ReesMicroCompletion F 𝔭.primeCompl) r • (a • v)
    rw [Algebra.smul_def, mul_smul]⟩

/-- Shift endomorphism on `MicroExtMod F Γ 𝔭 L'` implementing multiplication by `u`. -/
@[expose] noncomputable def microExtShift (L' : ℕ) :
    MicroExtMod F Γ 𝔭 L' →ₗ[ReesMicroCompletion F 𝔭.primeCompl] MicroExtMod F Γ 𝔭 L' :=
  let t := microParam F 𝔭.primeCompl; let l : Fin (L' + 1) := ⟨L', Nat.lt_succ_self L'⟩
  { toFun := fun v ↦ ⟨fun i ↦ if i.1 = 0 then t • v.val l else v.val ⟨i.1 - 1, by omega⟩,
      fun i ↦ by
        split_ifs with hi
        · exact microParam_smul_mem_microFilteredSubmodule F Γ 𝔭 _ _
        · exact microFilteredSubmodule_antitone F Γ 𝔭
            (Nat.sub_le_sub_left (Nat.sub_le i.1 1) L') (v.prop ⟨i.1 - 1, by omega⟩)⟩
    map_add' := fun u v ↦ MicroExtMod.ext F Γ 𝔭 (funext fun i ↦ by
      simp only [MicroExtMod.val_add, Pi.add_apply]; split_ifs
      · exact smul_add t _ _
      · rfl)
    map_smul' := fun a v ↦ MicroExtMod.ext F Γ 𝔭 (funext fun i ↦ by
      simp only [RingHom.id_apply, MicroExtMod.val_smul, Pi.smul_apply]; split_ifs
      · rw [← mul_smul, ← mul_smul, Subring.mem_center_iff.mp (microParam_mem_center F _) a]
      · rfl) }

/-- Explicit coordinate formula for `microExtShift`. -/
theorem microExtShift_val (L' : ℕ) (v : MicroExtMod F Γ 𝔭 L') (i : Fin (L' + 1)) :
    (microExtShift F Γ 𝔭 L' v).val i =
      if i.1 = 0 then microParam F 𝔭.primeCompl • v.val ⟨L', Nat.lt_succ_self L'⟩
      else v.val ⟨i.1 - 1, by omega⟩ := rfl

end

private theorem microExtShift_iterate_pow (L' : ℕ) (v : MicroExtMod F Γ 𝔭 L') :
    ((microExtShift F Γ 𝔭 L') ^ (L' + 1)) v = microParam F 𝔭.primeCompl • v := by
  have hiter : ∀ k : ℕ, k ≤ L' + 1 → ∀ (i : ℕ) (hi : i < L' + 1),
      (((microExtShift F Γ 𝔭 L') ^ k) v).val ⟨i, hi⟩ = if _ : k ≤ i then v.val ⟨i - k, by omega⟩
        else microParam F 𝔭.primeCompl • v.val ⟨i + (L' + 1) - k, by omega⟩ := Nat.rec
    (fun _ i hi ↦ by
      simp only [pow_zero, one_apply_eq_self, Nat.zero_le, ↓reduceDIte, Nat.sub_zero])
    (fun k ih hk i hi ↦ by
      have ih' := ih (Nat.le_of_succ_le hk)
      have hstep : ((microExtShift F Γ 𝔭 L' ^ (k + 1)) v).val ⟨i, hi⟩ =
          (microExtShift F Γ 𝔭 L' ((microExtShift F Γ 𝔭 L' ^ k) v)).val ⟨i, hi⟩ := by
        rw [pow_succ']; rfl
      rw [hstep, microExtShift_val]; dsimp only; by_cases hi0 : i = 0
      · subst hi0; simp only [↓reduceIte, Nat.zero_add]; rw [ih' L' (Nat.lt_succ_self L')]
        simp only [show k ≤ L' by omega, ↓reduceDIte]
        exact congrArg (fun j ↦ microParam F 𝔭.primeCompl • v.val j)
          (Fin.ext (show L' - k = L' + 1 - (k + 1) by omega))
      · simp only [hi0, ↓reduceIte]; rw [ih' (i - 1) (by omega)]
        by_cases hki : k + 1 ≤ i
        · simp only [hki, show k ≤ i - 1 by omega, ↓reduceDIte]
          exact congrArg v.val (Fin.ext (show i - 1 - k = i - (k + 1) by omega))
        · simp only [hki, show ¬ k ≤ i - 1 by omega, ↓reduceDIte]
          exact congrArg (fun j ↦ microParam F 𝔭.primeCompl • v.val j)
            (Fin.ext (show i - 1 + (L' + 1) - k = i + (L' + 1) - (k + 1) by omega)))
  refine MicroExtMod.ext F Γ 𝔭 (funext fun i ↦ ?_); have h0 := hiter (L' + 1) le_rfl i.1 i.isLt
  simp only [show ¬ L' + 1 ≤ i.1 by omega, ↓reduceDIte, Fin.eta] at h0
  rw [MicroExtMod.val_smul, Pi.smul_apply, h0]
  exact congrArg (fun j ↦ microParam F 𝔭.primeCompl • v.val j)
    (Fin.ext (Nat.add_sub_cancel i.1 (L' + 1)))

private noncomputable def microExtSmulAlgHom (L' : ℕ) :
    ReesMicroCompletion F 𝔭.primeCompl →ₐ[R] Module.End R (MicroExtMod F Γ 𝔭 L') :=
  { toFun := fun a ↦
      { toFun := fun v ↦ a • v, map_add' := fun _ _ ↦ smul_add a _ _
        map_smul' := fun r v ↦ by
          dsimp only [RingHom.id_apply]
          rw [← algebraMap_smul (ReesMicroCompletion F 𝔭.primeCompl) r v,
            ← algebraMap_smul (ReesMicroCompletion F 𝔭.primeCompl) r (a • v),
            ← mul_smul, ← mul_smul, (Algebra.commutes r a).symm] }
    map_one' := LinearMap.ext fun _ ↦ one_smul _ _
    map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ mul_smul _ _ _
    map_zero' := LinearMap.ext fun _ ↦ zero_smul _ _
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_smul _ _ _
    commutes' := fun _ ↦ LinearMap.ext fun _ ↦ algebraMap_smul _ _ _ }

private noncomputable def microExtModEvalHom (L' : ℕ) :
    Polynomial (ReesMicroCompletion F 𝔭.primeCompl) →ₐ[R] Module.End R (MicroExtMod F Γ 𝔭 L') :=
  Polynomial.eval₂AlgHom (microExtSmulAlgHom F Γ 𝔭 L')
    ((microExtShift F Γ 𝔭 L').restrictScalars R) fun a ↦
      show Commute _ _ from LinearMap.ext fun v ↦ ((microExtShift F Γ 𝔭 L').map_smul a v).symm

private theorem microExtModEvalHom_X_pow_apply (L' k : ℕ) (v : MicroExtMod F Γ 𝔭 L') :
    ((microExtModEvalHom F Γ 𝔭 L' Polynomial.X) ^ k) v = ((microExtShift F Γ 𝔭 L') ^ k) v := by
  have hX : microExtModEvalHom F Γ 𝔭 L' Polynomial.X =
      (microExtShift F Γ 𝔭 L').restrictScalars R := by
    dsimp only [microExtModEvalHom]; rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_X]
  rw [hX]; induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ']; exact congrArg (microExtShift F Γ 𝔭 L') ih

private theorem microExtModEvalHom_mem_ideal (L' : ℕ)
    {p : Polynomial (ReesMicroCompletion F 𝔭.primeCompl)}
    (hp : p ∈ microExtIdeal F 𝔭.primeCompl (L' + 1)) :
    microExtModEvalHom F Γ 𝔭 L' p = 0 :=
  (show microExtIdeal F 𝔭.primeCompl (L' + 1) ≤
      RingHom.ker (microExtModEvalHom F Γ 𝔭 L').toRingHom by
    dsimp only [microExtIdeal]
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_sub, map_pow, sub_eq_zero]
    refine LinearMap.ext fun v ↦ ?_
    change ((microExtModEvalHom F Γ 𝔭 L' Polynomial.X) ^ (L' + 1)) v =
      (microExtModEvalHom F Γ 𝔭 L' (Polynomial.C (microParam F 𝔭.primeCompl))) v
    rw [microExtModEvalHom_X_pow_apply, microExtShift_iterate_pow]
    dsimp only [microExtModEvalHom]; rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C]; rfl) hp

public section

/-- `R`-algebra endomorphism representation of `MicroExtRing F 𝔭.primeCompl (L' + 1)` on `M'`. -/
noncomputable def microExtModEndHom (L' : ℕ) :
    MicroExtRing F 𝔭.primeCompl (L' + 1) →ₐ[R] Module.End R (MicroExtMod F Γ 𝔭 L') :=
  Ideal.Quotient.liftₐ (microExtIdeal F 𝔭.primeCompl (L' + 1)) (microExtModEvalHom F Γ 𝔭 L')
    fun _ hp ↦ microExtModEvalHom_mem_ideal F Γ 𝔭 L' hp

/-- `S_ext`-module action on `M'` induced by `u ↦ microExtShift`. -/
noncomputable instance instModuleMicroExtRingMicroExtMod (L' : ℕ) :
    Module (MicroExtRing F 𝔭.primeCompl (L' + 1)) (MicroExtMod F Γ 𝔭 L') :=
  Module.compHom (MicroExtMod F Γ 𝔭 L') (microExtModEndHom F Γ 𝔭 L').toRingHom

/-- Scalar tower compatibility for `R → S_ext → M'`. -/
instance instIsScalarTowerRMicroExtRingMicroExtMod (L' : ℕ) :
    IsScalarTower R (MicroExtRing F 𝔭.primeCompl (L' + 1)) (MicroExtMod F Γ 𝔭 L') :=
  ⟨fun r s v ↦ by
    rw [Algebra.smul_def]
    change (microExtModEndHom F Γ 𝔭 L' (algebraMap R _ r * s)) v =
      r • (microExtModEndHom F Γ 𝔭 L' s) v
    rw [map_mul, AlgHom.commutes]; rfl⟩

/-- `u • v = microExtShift F Γ 𝔭 L' v`. -/
theorem microExtParam_smul_eq_shift (L' : ℕ) (v : MicroExtMod F Γ 𝔭 L') :
    microExtParam F 𝔭.primeCompl (L' + 1) • v = microExtShift F Γ 𝔭 L' v := by
  change (microExtModEvalHom F Γ 𝔭 L' Polynomial.X) v = _
  dsimp only [microExtModEvalHom]; rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_X]; rfl

/-- Scalar action of `microExtIncl F S (L' + 1) a` agrees with `a • v`. -/
theorem microExtIncl_smul (L' : ℕ) (a : ReesMicroCompletion F 𝔭.primeCompl)
    (v : MicroExtMod F Γ 𝔭 L') : microExtIncl F 𝔭.primeCompl (L' + 1) a • v = a • v := by
  change (microExtModEvalHom F Γ 𝔭 L' (Polynomial.C a)) v = _
  dsimp only [microExtModEvalHom]; rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C]; rfl

/-- Regularity of `microExtParam F S (L' + 1)` acting on `MicroExtMod F Γ 𝔭 L'`. -/
theorem microExtParam_smul_eq_zero_iff (L' : ℕ) (v : MicroExtMod F Γ 𝔭 L') :
    microExtParam F 𝔭.primeCompl (L' + 1) • v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv, smul_zero]⟩
  rw [microExtParam_smul_eq_shift] at hv; refine MicroExtMod.ext F Γ 𝔭 (funext fun i ↦ ?_)
  rw [MicroExtMod.val_zero, Pi.zero_apply]; by_cases hi : i.1 = L'
  · have hv0 : (microExtShift F Γ 𝔭 L' v).val ⟨0, Nat.zero_lt_succ L'⟩ = 0 := by rw [hv]; rfl
    rw [microExtShift_val] at hv0; simp only [↓reduceIte] at hv0
    rw [show i = ⟨L', Nat.lt_succ_self L'⟩ from Fin.ext hi]
    exact (microParam_smul_eq_zero_iff F Γ 𝔭.primeCompl _).mp hv0
  · have hi_lt : i.1 < L' + 1 := i.isLt
    have hvn : (microExtShift F Γ 𝔭 L' v).val ⟨i.1 + 1, by omega⟩ = 0 := by rw [hv]; rfl
    rw [microExtShift_val] at hvn; simp only [Nat.add_one_ne_zero, ↓reduceIte] at hvn
    rwa [show (⟨i.1 + 1 - 1, by omega⟩ : Fin (L' + 1)) = i from Fin.ext (Nat.add_sub_cancel i.1 1)]
      at hvn

/-- Regularity of `u ^ k` acting on `MicroExtMod F Γ 𝔭 L'`. -/
theorem microExtParam_pow_smul_eq_zero_iff (L' k : ℕ) (v : MicroExtMod F Γ 𝔭 L') :
    microExtParam F 𝔭.primeCompl (L' + 1) ^ k • v = 0 ↔ v = 0 :=
  Nat.rec (by simp only [pow_zero, one_smul])
    (fun _ ih ↦ by rw [pow_succ', mul_smul, microExtParam_smul_eq_zero_iff]; exact ih) k

/-- Lifting `a • v` across `microExtParam` when `a` reduces into the maximal ideal. -/
theorem exists_microExtParam_smul_eq_of_mem_maximalIdeal (L' : ℕ)
    (hL : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    {a : ReesMicroCompletion F 𝔭.primeCompl}
    (ha : microModParamHom F 𝔭.primeCompl a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭))
    (v : MicroExtMod F Γ 𝔭 L') :
    ∃ w : MicroExtMod F Γ 𝔭 L', microExtParam F 𝔭.primeCompl (L' + 1) • w = a • v := by
  have hv0 : a • v.val ⟨0, Nat.zero_lt_succ L'⟩ ∈ microFilteredSubmodule F Γ 𝔭 (L' + 1) := by
    simpa only [Nat.sub_zero] using
      smul_mem_microFilteredSubmodule_succ F Γ 𝔭 ha (v.prop ⟨0, Nat.zero_lt_succ L'⟩)
  obtain ⟨y, hy⟩ := exists_microParam_smul_eq_of_mem_microFilteredSubmodule_L F Γ 𝔭 hL hv0
  let w_fun : Fin (L' + 1) → ReesModuleMicroCompletion F Γ 𝔭.primeCompl :=
    fun i ↦ if hi : i.1 < L' then a • v.val ⟨i.1 + 1, by omega⟩ else y
  refine ⟨⟨w_fun, fun i ↦ ?_⟩, ?_⟩
  · dsimp only [w_fun]; split_ifs with hi
    · have h := smul_mem_microFilteredSubmodule_succ F Γ 𝔭 ha (v.prop ⟨i.1 + 1, by omega⟩)
      rwa [show L' - (i.1 + 1) + 1 = L' - i.1 by omega] at h
    · rw [show L' - i.1 = 0 by omega, microFilteredSubmodule_zero]; exact Submodule.mem_top
  · rw [microExtParam_smul_eq_shift]; refine MicroExtMod.ext F Γ 𝔭 (funext fun i ↦ ?_)
    rw [microExtShift_val, MicroExtMod.val_smul, Pi.smul_apply]; by_cases hi : i.1 = 0
    · simp only [↓reduceIte, w_fun, Nat.lt_irrefl, ↓reduceDIte,
        show i = ⟨0, Nat.zero_lt_succ L'⟩ from Fin.ext hi, hy.symm]
    · have hi_lt : i.1 < L' + 1 := i.isLt
      simp only [hi, ↓reduceIte, w_fun, show i.1 - 1 < L' by omega, ↓reduceDIte]
      exact congrArg (fun j ↦ a • v.val j) (Fin.ext (show i.1 - 1 + 1 = i.1 by omega))

/-- Lifting `a • v` across `u ^ k` for `a ∈ 𝔫 ^ k`. -/
theorem exists_microExtParam_pow_smul_eq_of_mem_comap_pow (L' : ℕ)
    (hL : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (k : ℕ) {a : ReesMicroCompletion F 𝔭.primeCompl}
    (ha : a ∈ (Ideal.comap (microModParamHom F 𝔭.primeCompl).toRingHom
      (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭))) ^ k)
    (v : MicroExtMod F Γ 𝔭 L') :
    ∃ w : MicroExtMod F Γ 𝔭 L', microExtParam F 𝔭.primeCompl (L' + 1) ^ k • w = a • v := by
  induction k generalizing a v with
  | zero => exact ⟨a • v, by rw [pow_zero, one_smul]⟩
  | succ k ih =>
    rw [ideal_pow_succ_left] at ha
    refine Submodule.mul_induction_on ha (fun r hr s hs ↦ ?_)
      fun _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₁ + w₂, by rw [smul_add, hw₁, hw₂, add_smul]⟩
    obtain ⟨w₁, hw₁⟩ := ih hs v
    obtain ⟨w₂, hw₂⟩ := exists_microExtParam_smul_eq_of_mem_maximalIdeal F Γ 𝔭 L' hL hr w₁
    exact ⟨w₂, by rw [pow_succ, mul_smul, hw₂, ← microExtIncl_smul F Γ 𝔭 L' r w₁, ← mul_smul,
      (Subring.mem_center_iff.mp (Subring.pow_mem (Subring.center _)
        (microExtParam_mem_center F 𝔭.primeCompl (L' + 1)) k)
        (microExtIncl F 𝔭.primeCompl (L' + 1) r)).symm, mul_smul, microExtIncl_smul, hw₁,
      mul_smul]⟩

end

end ModuleExt

end RootExtension

section TruncatedQuotient

variable {R A : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] [IsAlmostCommutative F]
  (𝔭 : Ideal (AssociatedGraded F)) [𝔭.IsPrime]

public section

/-- Truncation ideal `⟨u ^ K⟩ + ι_ext(𝔫 ^ K)` inside `MicroExtRing F 𝔭.primeCompl (L' + 1)`. -/
@[expose] noncomputable def microQuotIdeal (L' K : ℕ) :
    Ideal (MicroExtRing F 𝔭.primeCompl (L' + 1)) :=
  let S := 𝔭.primeCompl
  let 𝔫 := Ideal.comap (microModParamHom F S).toRingHom
    (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭))
  Ideal.span ({microExtParam F S (L' + 1) ^ K} ∪
    (microExtIncl F S (L' + 1)) '' ((𝔫 ^ K : Ideal (ReesMicroCompletion F S)) : Set _))

/-- Definitional unfolding of `microQuotIdeal`. -/
theorem microQuotIdeal_def (L' K : ℕ) :
    microQuotIdeal F 𝔭 L' K =
      let S := 𝔭.primeCompl
      let 𝔫 := Ideal.comap (microModParamHom F S).toRingHom
        (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭))
      Ideal.span ({microExtParam F S (L' + 1) ^ K} ∪
        (microExtIncl F S (L' + 1)) '' ((𝔫 ^ K : Ideal (ReesMicroCompletion F S)) : Set _)) := rfl

/-- Two-sidedness of `microQuotIdeal F 𝔭 L' K` when `K + 1 = d * (L' + 1)`. -/
theorem microQuotIdeal_isTwoSided {d : ℕ} (hd : HasCommutatorDegree F d) {L' K : ℕ}
    (hK : K + 1 = d * (L' + 1)) : (microQuotIdeal F 𝔭 L' K).IsTwoSided := by
  let S := 𝔭.primeCompl; let u := microExtParam F S (L' + 1)
  have huK : u ^ K ∈ microQuotIdeal F 𝔭 L' K := Ideal.subset_span (Set.mem_union_left _ rfl)
  refine Ideal.IsTwoSided.mk fun {a} b ha ↦ ?_; dsimp only [microQuotIdeal] at ha ⊢
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp only [zero_mul, Submodule.zero_mem])
    (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
    (fun r _ _ hx ↦ by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r hx) ha
  rcases hx with rfl | ⟨c, hc, rfl⟩
  · change u ^ K * b ∈ _; rw [(Subring.mem_center_iff.mp (Subring.pow_mem (Subring.center _)
      (microExtParam_mem_center F S (L' + 1)) K) b).symm]; exact Ideal.mul_mem_left _ b huK
  · obtain ⟨w, hw⟩ := exists_commutator_eq_microExtParam_pow_mul F hd S (L' + 1)
      (microExtIncl F S (L' + 1) c) b
    rw [eq_add_of_sub_eq' hw, ← hK, pow_succ', mul_assoc]
    have hu_w : u * w * u ^ K = u * (u ^ K * w) := by rw [mul_assoc, Subring.mem_center_iff.mp
      (Subring.pow_mem (Subring.center _) (microExtParam_mem_center F S (L' + 1)) K) w]
    refine Submodule.add_mem _ (Ideal.mul_mem_left _ b
      (Ideal.subset_span (Set.mem_union_right _ ⟨c, hc, rfl⟩))) ?_
    rw [← hu_w]; exact Ideal.mul_mem_left _ (u * w) huK

/-- Truncated microlocal quotient `MicroQuotRing F 𝔭 L' K := S_ext / microQuotIdeal F 𝔭 L' K`. -/
@[expose] noncomputable def MicroQuotRing (L' K : ℕ) : Type _ :=
  MicroExtRing F 𝔭.primeCompl (L' + 1) ⧸ microQuotIdeal F 𝔭 L' K

/-- Definitional unfolding of `MicroQuotRing`. -/
theorem MicroQuotRing_def (L' K : ℕ) :
    MicroQuotRing F 𝔭 L' K =
      (MicroExtRing F 𝔭.primeCompl (L' + 1) ⧸ microQuotIdeal F 𝔭 L' K) := rfl

/-- Commutative ring structure on `MicroQuotRing F 𝔭 L' K` when `K + 1 = d * (L' + 1)`. -/
@[expose, instance_reducible]
noncomputable def microQuotCommRing {d : ℕ} (hd : HasCommutatorDegree F d)
    {L' K : ℕ} (hK : K + 1 = d * (L' + 1)) : CommRing (MicroQuotRing F 𝔭 L' K) :=
  let _ := microQuotIdeal_isTwoSided F 𝔭 hd hK
  { Ideal.Quotient.ring (microQuotIdeal F 𝔭 L' K) with
    mul_comm := fun a b ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      change Ideal.Quotient.mk _ (x * y) = Ideal.Quotient.mk _ (y * x)
      let u := microExtParam F 𝔭.primeCompl (L' + 1)
      obtain ⟨w, hw⟩ := exists_commutator_eq_microExtParam_pow_mul F hd 𝔭.primeCompl (L' + 1) x y
      refine Ideal.Quotient.eq.mpr ?_; rw [hw, ← hK, pow_succ', mul_assoc]
      have hu_w : u * w * u ^ K = u * (u ^ K * w) := by rw [mul_assoc, Subring.mem_center_iff.mp
        (Subring.pow_mem (Subring.center _) (microExtParam_mem_center F _ (L' + 1)) K) w,
        ← mul_assoc]
      rw [← hu_w]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_union_left _ rfl)) }

/-- Quotient ring homomorphism `MicroExtRing F 𝔭.primeCompl (L' + 1) →+* MicroQuotRing F 𝔭 L' K`. -/
@[expose] noncomputable def microQuotMk {d : ℕ} (hd : HasCommutatorDegree F d)
    {L' K : ℕ} (hK : K + 1 = d * (L' + 1)) :
    @RingHom (MicroExtRing F 𝔭.primeCompl (L' + 1)) (MicroQuotRing F 𝔭 L' K) _
      (microQuotCommRing F 𝔭 hd hK).toNonAssocSemiring :=
  let _ := microQuotIdeal_isTwoSided F 𝔭 hd hK; Ideal.Quotient.mk (microQuotIdeal F 𝔭 L' K)

/-- Surjectivity of `microQuotMk`. -/
theorem microQuotMk_surjective {d : ℕ} (hd : HasCommutatorDegree F d)
    {L' K : ℕ} (hK : K + 1 = d * (L' + 1)) : Function.Surjective (microQuotMk F 𝔭 hd hK) :=
  fun q ↦ let _ := microQuotIdeal_isTwoSided F 𝔭 hd hK; Ideal.Quotient.mk_surjective q

/-- Kernel characterization of `microQuotMk`. -/
theorem microQuotMk_eq_zero_iff {d : ℕ} (hd : HasCommutatorDegree F d)
    {L' K : ℕ} (hK : K + 1 = d * (L' + 1)) (x : MicroExtRing F 𝔭.primeCompl (L' + 1)) :
    @Eq (MicroQuotRing F 𝔭 L' K) (microQuotMk F 𝔭 hd hK x)
      (@Zero.zero _ (microQuotCommRing F 𝔭 hd hK).toZero) ↔ x ∈ microQuotIdeal F 𝔭 L' K :=
  let _ := microQuotIdeal_isTwoSided F 𝔭 hd hK; Ideal.Quotient.eq_zero_iff_mem

/-- Universal property of `MicroQuotRing F 𝔭 L' K`. -/
noncomputable def microQuotLift {S : Type*} [CommSemiring S] {d : ℕ}
    (hd : HasCommutatorDegree F d) {L' K : ℕ} (hK : K + 1 = d * (L' + 1))
    (f : MicroExtRing F 𝔭.primeCompl (L' + 1) →+* S)
    (hf : ∀ a ∈ microQuotIdeal F 𝔭 L' K, f a = 0) :
    @RingHom (MicroQuotRing F 𝔭 L' K) S (microQuotCommRing F 𝔭 hd hK).toNonAssocSemiring _ :=
  let _ := microQuotIdeal_isTwoSided F 𝔭 hd hK; Ideal.Quotient.lift (microQuotIdeal F 𝔭 L' K) f hf

/-- Descended `MicroQuotRing`-module structure on any annihilated `MicroExtRing`-module. -/
@[expose, instance_reducible]
noncomputable def microQuotModule {d : ℕ} (hd : HasCommutatorDegree F d)
    {L' K : ℕ} (hK : K + 1 = d * (L' + 1)) {V : Type*} [AddCommGroup V]
    [Module (MicroExtRing F 𝔭.primeCompl (L' + 1)) V]
    (hJ : microQuotIdeal F 𝔭 L' K ≤ Module.annihilator (MicroExtRing F 𝔭.primeCompl (L' + 1)) V) :
    @Module (MicroQuotRing F 𝔭 L' K) V (microQuotCommRing F 𝔭 hd hK).toSemiring _ :=
  let _ := microQuotIdeal_isTwoSided F 𝔭 hd hK; let _ := microQuotCommRing F 𝔭 hd hK
  Module.compHom V (Ideal.Quotient.lift (microQuotIdeal F 𝔭 L' K)
    (Module.toAddMonoidEnd (MicroExtRing F 𝔭.primeCompl (L' + 1)) V)
    fun _ ha ↦ AddMonoidHom.ext fun v ↦ (Module.mem_annihilator.mp (hJ ha)) v)

/-- Scalar action of `microQuotMk F 𝔭 hd hK s` agrees with `s • v` via `microQuotModule`. -/
theorem microQuotMk_smul {d : ℕ} {hd : HasCommutatorDegree F d}
    {L' K : ℕ} {hK : K + 1 = d * (L' + 1)} {V : Type*} [AddCommGroup V]
    [Module (MicroExtRing F 𝔭.primeCompl (L' + 1)) V]
    {hJ : microQuotIdeal F 𝔭 L' K ≤ Module.annihilator (MicroExtRing F 𝔭.primeCompl (L' + 1)) V}
    (s : MicroExtRing F 𝔭.primeCompl (L' + 1)) (v : V) :
    let _ := microQuotCommRing F 𝔭 hd hK
    let _ := microQuotModule F 𝔭 hd hK hJ
    microQuotMk F 𝔭 hd hK s • v = s • v := by
  let _ := microQuotIdeal_isTwoSided F 𝔭 hd hK
  dsimp only [microQuotMk, microQuotModule]
  exact congrArg (fun f : AddMonoid.End V ↦ f v)
    (Ideal.Quotient.lift_mk (microQuotIdeal F 𝔭 L' K)
      (Module.toAddMonoidEnd (MicroExtRing F 𝔭.primeCompl (L' + 1)) V)
      fun _ ha ↦ AddMonoidHom.ext fun w ↦ (Module.mem_annihilator.mp (hJ ha)) w)

end

private theorem ideal_sup_pow_two_mul_eq_bot {C : Type*} [CommRing C] {I₁ I₂ : Ideal C}
    {K : ℕ} (h1 : I₁ ^ K = ⊥) (h2 : I₂ ^ K = ⊥) : (I₁ ⊔ I₂) ^ (2 * K) = ⊥ := by
  have hsup : ∀ n : ℕ, (I₁ ⊔ I₂) ^ n ≤ ⨆ i : Fin (n + 1), I₁ ^ i.1 * I₂ ^ (n - i.1) := by
    intro n; induction n with
    | zero =>
      rw [pow_zero]; exact le_iSup_of_le ⟨0, Nat.zero_lt_one⟩
        (by simp only [pow_zero, Nat.sub_zero, one_mul, le_refl])
    | succ n ih =>
      rw [pow_succ]; refine le_trans (Ideal.mul_mono_left ih) ?_; rw [Ideal.iSup_mul]
      refine iSup_le fun i ↦ ?_; have hi_lt : i.1 < n + 1 := i.isLt; rw [Ideal.mul_sup]
      refine sup_le (le_iSup_of_le ⟨i.1 + 1, by omega⟩ ?_) (le_iSup_of_le ⟨i.1, by omega⟩ ?_)
      · dsimp only; rw [show n + 1 - (i.1 + 1) = n - i.1 by omega, pow_succ I₁ i.1,
          show I₁ ^ i.1 * I₂ ^ (n - i.1) * I₁ = I₁ ^ i.1 * I₁ * I₂ ^ (n - i.1) by ac_rfl]
      · dsimp only; rw [show n + 1 - i.1 = (n - i.1) + 1 by omega, pow_succ I₂ (n - i.1),
          mul_assoc]
  rw [eq_bot_iff]; refine le_trans (hsup (2 * K)) (iSup_le fun i ↦ ?_); by_cases hi : K ≤ i.1
  · exact Ideal.mul_le.mpr fun _ ha b _ ↦
      Ideal.mul_mem_right b ⊥ ((h1 ▸ Ideal.pow_le_pow_right hi) ha)
  · have hle : I₂ ^ (2 * K - i.1) ≤ ⊥ := h2 ▸ Ideal.pow_le_pow_right (show K ≤ 2 * K - i.1 by omega)
    exact Ideal.mul_le.mpr fun a _ _ hb ↦ Ideal.mul_mem_left _ a (hle hb)

public section

/-- Residue field projection and Cohen coefficient section for `MicroQuotRing F 𝔭 L' K`. -/
structure MicroQuotSection {d : ℕ} (hd : HasCommutatorDegree F d) {L' K : ℕ}
    (hK : K + 1 = d * (L' + 1)) where
  /-- Quotient projection `MicroQuotRing F 𝔭 L' K →+* ResidueField (Localization.AtPrime 𝔭)`. -/
  projC : @RingHom (MicroQuotRing F 𝔭 L' K) (IsLocalRing.ResidueField (Localization.AtPrime 𝔭))
    (microQuotCommRing F 𝔭 hd hK).toNonAssocSemiring _
  /-- Coefficient-field section `ResidueField (Localization.AtPrime 𝔭) →+* MicroQuotRing`. -/
  s₀ : @RingHom (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)) (MicroQuotRing F 𝔭 L' K) _
    (microQuotCommRing F 𝔭 hd hK).toNonAssocSemiring
  /-- Compatibility with the microlocal symbol map `microModParamHom`. -/
  π_incl : ∀ x, projC (microQuotMk F 𝔭 hd hK (microExtIncl F 𝔭.primeCompl (L' + 1) x)) =
    IsLocalRing.residue _ (microModParamHom F 𝔭.primeCompl x)
  /-- `microExtParam` maps to `0` under `projC`. -/
  π_u : projC (microQuotMk F 𝔭 hd hK (microExtParam F 𝔭.primeCompl (L' + 1))) = 0
  /-- `s₀` splits `projC`. -/
  π_s₀ : ∀ c, projC (s₀ c) = c
  /-- Kernel decomposition `ker projC = ι_ext(𝔫) + u · S_ext`. -/
  ker_decomp : ∀ x, projC x = 0 →
    ∃ a ∈ Ideal.comap (microModParamHom F 𝔭.primeCompl).toRingHom
        (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭)),
      ∃ w : MicroExtRing F 𝔭.primeCompl (L' + 1),
        x = microQuotMk F 𝔭 hd hK (microExtIncl F 𝔭.primeCompl (L' + 1) a +
          microExtParam F 𝔭.primeCompl (L' + 1) * w)

/-- Existence of a residue field section on `MicroQuotRing F 𝔭 L' K` over `ℚ`. -/
theorem exists_microQuot_section [_root_.Algebra ℚ R] {d : ℕ}
    (hd : HasCommutatorDegree F d) {L' K : ℕ} (hK1 : 1 ≤ K) (hK : K + 1 = d * (L' + 1)) :
    Nonempty (MicroQuotSection F 𝔭 hd hK) := by
  let _ := microQuotCommRing F 𝔭 hd hK; let S := 𝔭.primeCompl; let P_p := Localization.AtPrime 𝔭
  let k₀ := IsLocalRing.ResidueField P_p; let 𝔪 := IsLocalRing.maximalIdeal P_p
  let σ_R := microModParamHom F S; let 𝔫 := Ideal.comap σ_R.toRingHom 𝔪
  let ι_ext := microExtIncl F S (L' + 1); let u := microExtParam F S (L' + 1)
  let mkC := microQuotMk F 𝔭 hd hK; let Q_C := MicroQuotRing F 𝔭 L' K
  let res := IsLocalRing.residue P_p; let ρ₀ := res.comp σ_R.toRingHom
  let φ_poly : Polynomial (ReesMicroCompletion F S) →+* k₀ := Polynomial.eval₂RingHom ρ₀ 0
  have hφ_poly_ideal : ∀ p ∈ microExtIdeal F S (L' + 1), φ_poly p = 0 := fun p hp ↦
    (show microExtIdeal F S (L' + 1) ≤ RingHom.ker φ_poly by
      dsimp only [microExtIdeal, φ_poly, ρ₀]; rw [Ideal.span_singleton_le_iff_mem,
        RingHom.mem_ker, map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_C, zero_pow (Nat.succ_ne_zero L'), RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        (microModParamHom_eq_zero_iff F S _).mpr ⟨1, (mul_one _).symm⟩, map_zero, sub_self]) hp
  let φ_ext : MicroExtRing F S (L' + 1) →+* k₀ := Ideal.Quotient.lift _ φ_poly hφ_poly_ideal
  have hφ_ext_incl : ∀ x, φ_ext (ι_ext x) = res (σ_R x) := fun x ↦ by
    dsimp only [φ_ext, ι_ext, microExtIncl, microExtMk, AlgHom.comp_apply, Polynomial.CAlgHom_apply]
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.lift_mk]; exact Polynomial.eval₂_C ρ₀ 0
  have hφ_ext_param : φ_ext u = 0 := by
    dsimp only [φ_ext, u, microExtParam, microExtMk]
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.lift_mk]; exact Polynomial.eval₂_X ρ₀ 0
  have hJ_le : ∀ s ∈ microQuotIdeal F 𝔭 L' K, φ_ext s = 0 := fun s hs ↦
    (show microQuotIdeal F 𝔭 L' K ≤ RingHom.ker φ_ext by
      dsimp only [microQuotIdeal]; rw [Ideal.span_le]; rintro x (rfl | ⟨c, hc, rfl⟩)
      · rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, hφ_ext_param, zero_pow (Nat.ne_of_gt hK1)]
      · rw [SetLike.mem_coe, RingHom.mem_ker, hφ_ext_incl, IsLocalRing.residue_eq_zero_iff]
        exact (Ideal.pow_le_self (I := 𝔫) (Nat.ne_of_gt hK1) hc : c ∈ 𝔫)) hs
  let π_C : Q_C →+* k₀ := microQuotLift F 𝔭 hd hK φ_ext hJ_le
  have hπ_incl : ∀ x, π_C (mkC (ι_ext x)) = res (σ_R x) := hφ_ext_incl
  have hπ_surj : Function.Surjective π_C := fun c ↦ by
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective c
    obtain ⟨x, rfl⟩ := microModParamHom_surjective F S y; exact ⟨mkC (ι_ext x), hπ_incl x⟩
  have hker_decomp : ∀ x, π_C x = 0 → ∃ a ∈ 𝔫, ∃ w : MicroExtRing F S (L' + 1),
      x = mkC (ι_ext a + u * w) := by
    intro x hx; obtain ⟨s, rfl⟩ := microQuotMk_surjective F 𝔭 hd hK x
    obtain ⟨p, rfl⟩ := microExtMk_surjective F S (L' + 1) s
    have hp0 : res (σ_R (p.coeff 0)) = 0 := by
      change φ_poly p = 0 at hx
      have h0 : φ_poly (Polynomial.X * p.divX + Polynomial.C (p.coeff 0)) =
          res (σ_R (p.coeff 0)) := by
        dsimp only [φ_poly]; rw [map_add, map_mul, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, zero_mul, zero_add, Polynomial.eval₂_C]; rfl
      rw [Polynomial.X_mul_divX_add, hx] at h0; exact h0.symm
    refine ⟨p.coeff 0, (IsLocalRing.residue_eq_zero_iff _).mp hp0,
      microExtMk F S (L' + 1) p.divX, congrArg _ ?_⟩
    rw [← show microExtMk F S (L' + 1) (Polynomial.X * p.divX + Polynomial.C (p.coeff 0)) =
      ι_ext (p.coeff 0) + u * microExtMk F S (L' + 1) p.divX by
      rw [map_add, map_mul, add_comm (microExtMk F S (L' + 1) Polynomial.X * _)]; rfl,
      Polynomial.X_mul_divX_add]
  have hker_max : (RingHom.ker π_C).IsMaximal := RingHom.ker_isMaximal_of_surjective π_C hπ_surj
  let u_C : Q_C := mkC u; let incl_C : ReesMicroCompletion F S →+* Q_C := mkC.comp ι_ext.toRingHom
  let I₁ : Ideal Q_C := Ideal.span {u_C}; let I₂ : Ideal Q_C := Ideal.span (incl_C '' (𝔫 : Set _))
  have hker_le_sup : RingHom.ker π_C ≤ I₁ ⊔ I₂ := fun x hx ↦ by
    obtain ⟨a, ha, w, rfl⟩ := hker_decomp x hx; rw [RingHom.map_add mkC, RingHom.map_mul mkC]
    exact Submodule.add_mem _ (Submodule.mem_sup_right (Ideal.subset_span ⟨a, ha, rfl⟩))
      (Submodule.mem_sup_left (Ideal.mul_mem_right _ I₁ (Ideal.subset_span rfl)))
  have hI₁_pow : I₁ ^ K = ⊥ := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]; change mkC u ^ K = 0
    rw [← RingHom.map_pow]; exact (microQuotMk_eq_zero_iff F 𝔭 hd hK _).mpr
      (Ideal.subset_span (Set.mem_union_left _ rfl))
  have hI₂_pow : I₂ ^ K = ⊥ := by
    have hpow_le : ∀ k : ℕ, I₂ ^ k ≤ Ideal.span (incl_C '' ((𝔫 ^ k : Ideal _) : Set _)) :=
      Nat.rec (fun x _ ↦ by
        rw [Submodule.pow_zero, Ideal.one_eq_top, show x = x * incl_C 1 by rw [map_one, mul_one]]
        exact Ideal.mul_mem_left _ x (Ideal.subset_span ⟨1, Submodule.mem_top, rfl⟩)) fun _ ih ↦ by
        rw [Submodule.pow_succ, Submodule.pow_succ]; refine le_trans (Ideal.mul_mono_left ih) ?_
        rw [Ideal.span_mul_span, Ideal.span_le]; rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        dsimp only; rw [← map_mul]; exact Ideal.subset_span ⟨a * b, Ideal.mul_mem_mul ha hb, rfl⟩
    rw [eq_bot_iff]; refine le_trans (hpow_le K) (Ideal.span_le.mpr ?_)
    rintro _ ⟨a, ha, rfl⟩; change mkC (ι_ext a) = 0
    exact (microQuotMk_eq_zero_iff F 𝔭 hd hK _).mpr
      (Ideal.subset_span (Set.mem_union_right _ ⟨a, ha, rfl⟩))
  have hker_pow : (RingHom.ker π_C) ^ (2 * K) = ⊥ := by
    have hpow_mono : ∀ n : ℕ, (RingHom.ker π_C) ^ n ≤ (I₁ ⊔ I₂) ^ n := Nat.rec
      (by rw [pow_zero, pow_zero]) (fun _ ih ↦ by
        rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hker_le_sup)
    rw [eq_bot_iff, ← ideal_sup_pow_two_mul_eq_bot hI₁_pow hI₂_pow]; exact hpow_mono (2 * K)
  let _ : IsLocalRing Q_C := isLocalRing_of_isMaximal_pow_eq_bot hker_max hker_pow
  have hmax_eq : IsLocalRing.maximalIdeal Q_C = RingHom.ker π_C := (hker_max.eq_of_le
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top
    (Ideal.IsPrime.le_of_pow_le (hker_pow ▸ bot_le))).symm
  let _ : Module Q_C Q_C := Semiring.toModule
  let algQ_C : _root_.Algebra ℚ Q_C := RingHom.toAlgebra
    (incl_C.comp ((algebraMap R (ReesMicroCompletion F S)).comp (algebraMap ℚ R)))
  obtain ⟨s₀', hs₀'⟩ := @TauCeti.exists_residueFieldSection ℚ Q_C _ _ _ algQ_C
    (isAdicComplete_of_pow_eq_bot (by rw [hmax_eq, hker_pow]))
  let e_fwd : IsLocalRing.ResidueField Q_C ≃+* k₀ :=
    (Ideal.quotEquivOfEq hmax_eq).trans (RingHom.quotientKerEquivOfSurjective hπ_surj)
  refine ⟨⟨π_C, s₀'.comp e_fwd.symm.toRingHom, hπ_incl, hφ_ext_param, fun c ↦ ?_, hker_decomp⟩⟩
  have he : ∀ y : Q_C, e_fwd (IsLocalRing.residue _ y) = π_C y := fun _ ↦ rfl
  change π_C (s₀' (e_fwd.symm c)) = c; rw [← he, hs₀', e_fwd.apply_symm_apply]

end

end TruncatedQuotient

section TraceOperators

variable {R A M : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] [IsAlmostCommutative F]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  (Γ : ℕ → Submodule R M) [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
  (𝔭 : Ideal (AssociatedGraded F)) [𝔭.IsPrime]

public section

/-- Lifting an element `T₀` into an `R`-linear operator `T_op` satisfying `u • T_op = T₀ •` on `M'`
that commutes with `S_ext` modulo `u ^ K`. -/
theorem exists_lift_microOp {d : ℕ} (hd : HasCommutatorDegree F d) {L' K : ℕ}
    (hL : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hK : K + 1 = d * (L' + 1)) {T₀ : ReesMicroCompletion F 𝔭.primeCompl}
    (hT₀ : microModParamHom F 𝔭.primeCompl T₀ ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭)) :
    ∃ T_op : MicroExtMod F Γ 𝔭 L' →ₗ[R] MicroExtMod F Γ 𝔭 L',
      (∀ m, microExtParam F 𝔭.primeCompl (L' + 1) • T_op m = T₀ • m) ∧
      (∀ (s : MicroExtRing F 𝔭.primeCompl (L' + 1)) m, T_op (s • m) - s • T_op m ∈
        Ideal.span ({microExtParam F 𝔭.primeCompl (L' + 1) ^ K} :
          Set (MicroExtRing F 𝔭.primeCompl (L' + 1))) •
          (⊤ : Submodule (MicroExtRing F 𝔭.primeCompl (L' + 1)) (MicroExtMod F Γ 𝔭 L'))) := by
  let S := 𝔭.primeCompl; let S_ext := MicroExtRing F S (L' + 1)
  let u := microExtParam F S (L' + 1); let M' := MicroExtMod F Γ 𝔭 L'
  have hu_cancel : ∀ {m₁ m₂ : M'}, u • m₁ = u • m₂ → m₁ = m₂ := fun h ↦ sub_eq_zero.mp
    ((microExtParam_smul_eq_zero_iff F Γ 𝔭 L' _).mp (by rw [smul_sub, h, sub_self]))
  have hex : ∀ m : M', ∃ w : M', u • w = T₀ • m :=
    fun m ↦ exists_microExtParam_smul_eq_of_mem_maximalIdeal F Γ 𝔭 L' hL hT₀ m
  let T_fun := fun m ↦ Classical.choose (hex m)
  have hT_spec : ∀ m, u • T_fun m = T₀ • m := fun m ↦ Classical.choose_spec (hex m)
  have hr_smul : ∀ (r : R) (v : M'), algebraMap R S_ext r • v = r • v := fun r v ↦ by
    rw [← AlgHom.commutes (microExtIncl F S (L' + 1)) r, microExtIncl_smul,
      algebraMap_smul (ReesMicroCompletion F S) r v]
  let T_op : M' →ₗ[R] M' :=
    { toFun := T_fun
      map_add' := fun _ _ ↦ hu_cancel (by rw [smul_add, hT_spec, hT_spec, hT_spec, smul_add])
      map_smul' := fun r m ↦ hu_cancel <| by
        dsimp only [RingHom.id_apply]; rw [← hr_smul r (T_fun m), ← mul_smul,
          (Algebra.commutes r u).symm, mul_smul, hr_smul, hT_spec (r • m),
          ← algebraMap_smul (ReesMicroCompletion F S) r m, ← mul_smul, ← Algebra.commutes r T₀,
          mul_smul, algebraMap_smul (ReesMicroCompletion F S) r (T₀ • m), hT_spec m] }
  refine ⟨T_op, hT_spec, fun s m ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_commutator_eq_microExtParam_pow_mul F hd S (L' + 1)
    (microExtIncl F S (L' + 1) T₀) s
  rw [hu_cancel (show u • (T_op (s • m) - s • T_op m) = u • (u ^ K • (w • m)) by
    rw [smul_sub]; change u • T_fun (s • m) - u • (s • T_fun m) = u • (u ^ K • (w • m))
    rw [hT_spec (s • m), ← mul_smul u s (T_fun m),
      (Subring.mem_center_iff.mp (microExtParam_mem_center F S (L' + 1)) s).symm, mul_smul s u _,
      hT_spec m, ← microExtIncl_smul F Γ 𝔭 L' T₀ (s • m), ← microExtIncl_smul F Γ 𝔭 L' T₀ m,
      ← mul_smul, ← mul_smul, ← sub_smul, hw, ← hK, pow_succ', mul_assoc, mul_smul, mul_smul])]
  exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top

/-- Annihilation of `𝔪^k E / 𝔪^{k+1} E` by the maximal ideal `𝔪`. -/
theorem microGradedQuot_ann (k : ℕ) :
    let P_p := Localization.AtPrime 𝔭; let 𝔪 := IsLocalRing.maximalIdeal P_p
    let E := LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)
    let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup P_p
    let N : ℕ → Submodule P_p E := fun j ↦ 𝔪 ^ j • (⊤ : Submodule P_p E)
    𝔪 ≤ Module.annihilator P_p (N k ⧸ (N (k + 1)).comap (N k).subtype) := by
  intro P_p 𝔪 E _ N b hb; rw [Module.mem_annihilator]; intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.subtype_apply, Submodule.coe_smul]
  dsimp only [N]; rw [pow_succ', ← ideal_smul_ideal_smul 𝔪 (𝔪 ^ k) (⊤ : Submodule P_p E)]
  exact Submodule.smul_mem_smul hb y.2

/-- Finite-dimensionality of `𝔪^k E / 𝔪^{k+1} E` over the residue field of `P_p`. -/
theorem microGradedQuot_finite [IsNoetherianRing (AssociatedGraded F)]
    (hgood : IsGoodModuleFiltration F Γ) (k : ℕ) :
    let P_p := Localization.AtPrime 𝔭; let 𝔪 := IsLocalRing.maximalIdeal P_p
    let E := LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)
    let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup P_p
    let N : ℕ → Submodule P_p E := fun j ↦ 𝔪 ^ j • (⊤ : Submodule P_p E)
    let _ : Module (IsLocalRing.ResidueField P_p) (N k ⧸ (N (k + 1)).comap (N k).subtype) :=
      moduleQuotientOfLeAnnihilator 𝔪 (microGradedQuot_ann F Γ 𝔭 k)
    Module.Finite (IsLocalRing.ResidueField P_p) (N k ⧸ (N (k + 1)).comap (N k).subtype) := by
  intro P_p 𝔪 E _ N _; let k₀ := IsLocalRing.ResidueField P_p
  let Qk := N k ⧸ (N (k + 1)).comap (N k).subtype
  let _ : IsNoetherianRing P_p := @IsLocalization.isNoetherianRing
    (AssociatedGraded F) _ 𝔭.primeCompl P_p _ _ _ inferInstance
  have _ : Module.Finite (AssociatedGraded F) (AssociatedGradedModule Γ) :=
    ((isGoodModuleFiltration_iff F Γ).mp hgood).2
  have _ : Module.Finite P_p E := Module.Finite.of_isLocalizedModule 𝔭.primeCompl
    (LocalizedModule.mkLinearMap 𝔭.primeCompl (AssociatedGradedModule Γ))
  let _ : Module.Finite P_p (N k) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (N k))
  let _ : Module.Finite P_p Qk := Module.Finite.quotient P_p ((N (k + 1)).comap (N k).subtype)
  obtain ⟨s, hs⟩ := (Module.finite_def (R := P_p) (M := Qk)).mp inferInstance
  refine (Module.finite_def (R := k₀) (M := Qk)).mpr ⟨s, top_unique fun q _ ↦ ?_⟩
  refine Submodule.span_induction (fun _ hx ↦ Submodule.subset_span hx) (Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ Submodule.add_mem _ hx hy)
    (fun r x _ hx ↦ by change IsLocalRing.residue P_p r • x ∈ _; exact Submodule.smul_mem _ _ hx)
    (hs ▸ Submodule.mem_top : q ∈ Submodule.span P_p (s : Set Qk))

/-- Isolated quotient addition compatibility on `N k ⧸ (N (k + 1)).comap (N k).subtype`. -/
theorem microGradedQuot_mk_add (k : ℕ)
    {e₁ e₂ e₃ : LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)}
    (h1 : e₁ ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ k • (⊤ : Submodule _ _))
    (h2 : e₂ ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ k • (⊤ : Submodule _ _))
    (h3 : e₃ ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ k • (⊤ : Submodule _ _))
    (he : e₃ = e₁ + e₂) :
    let P_p := Localization.AtPrime 𝔭; let 𝔪 := IsLocalRing.maximalIdeal P_p
    let E := LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)
    let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup P_p
    let N : ℕ → Submodule P_p E := fun j ↦ 𝔪 ^ j • (⊤ : Submodule P_p E)
    (Submodule.Quotient.mk ⟨e₃, h3⟩ : N k ⧸ (N (k + 1)).comap (N k).subtype) =
      Submodule.Quotient.mk ⟨e₁, h1⟩ + Submodule.Quotient.mk ⟨e₂, h2⟩ := by
  intro P_p 𝔪 E _ N; rw [← Submodule.Quotient.mk_add]
  exact congrArg Submodule.Quotient.mk (Subtype.ext he)

/-- Isolated quotient scalar action compatibility on `N k ⧸ (N (k + 1)).comap (N k).subtype`. -/
theorem microGradedQuot_mk_smul (k : ℕ) (r : Localization.AtPrime 𝔭)
    {e₁ e₂ : LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)}
    (h1 : e₁ ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ k • (⊤ : Submodule _ _))
    (h2 : e₂ ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ k • (⊤ : Submodule _ _))
    (he : e₂ = r • e₁) :
    let P_p := Localization.AtPrime 𝔭; let 𝔪 := IsLocalRing.maximalIdeal P_p
    let E := LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)
    let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup P_p
    let N : ℕ → Submodule P_p E := fun j ↦ 𝔪 ^ j • (⊤ : Submodule P_p E)
    let _ : Module (IsLocalRing.ResidueField P_p) (N k ⧸ (N (k + 1)).comap (N k).subtype) :=
      moduleQuotientOfLeAnnihilator 𝔪 (microGradedQuot_ann F Γ 𝔭 k)
    (Submodule.Quotient.mk ⟨e₂, h2⟩ : N k ⧸ (N (k + 1)).comap (N k).subtype) =
      IsLocalRing.residue P_p r • Submodule.Quotient.mk ⟨e₁, h1⟩ := by
  intro P_p 𝔪 E _ N _
  change _ = r • (Submodule.Quotient.mk ⟨e₁, h1⟩ : N k ⧸ (N (k + 1)).comap (N k).subtype)
  rw [← Submodule.Quotient.mk_smul]; exact congrArg Submodule.Quotient.mk (Subtype.ext he)

end

end TraceOperators

section Witnesses

public section

/-- Non-degenerate witness for `exists_microQuot_section` over the rank-1 rational Weyl algebra
at the minimal prime `⊥` of its Bernstein associated graded polynomial ring
(`d = 2, L' = 0, K = 1`). -/
example :
    let F := WeylAlgebra.bernsteinFiltration ℚ (Fin 1)
    let _ : IsDomain (AssociatedGraded F) :=
      (WeylAlgebra.associatedGradedBernsteinEquiv ℚ (Fin 1)).symm.toMulEquiv.isDomain
        (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ)
    let 𝔭 : Ideal (AssociatedGraded F) := ⊥
    Nontrivial (ReesMicroCompletion F 𝔭.primeCompl) ∧
      Nonempty (MicroQuotSection F 𝔭
        (WeylAlgebra.hasCommutatorDegree_bernsteinFiltration (k := ℚ) (σ := Fin 1))
        (by decide : 1 + 1 = 2 * (0 + 1))) := by
  let F := WeylAlgebra.bernsteinFiltration ℚ (Fin 1)
  let _ : IsDomain (AssociatedGraded F) :=
    (WeylAlgebra.associatedGradedBernsteinEquiv ℚ (Fin 1)).symm.toMulEquiv.isDomain
      (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ)
  let 𝔭 : Ideal (AssociatedGraded F) := ⊥
  exact ⟨nontrivial_reesMicroCompletion F (fun h ↦ h (Ideal.zero_mem 𝔭)),
    exists_microQuot_section F 𝔭
      (WeylAlgebra.hasCommutatorDegree_bernsteinFiltration (k := ℚ) (σ := Fin 1))
      le_rfl (by decide : 1 + 1 = 2 * (0 + 1))⟩

end

end Witnesses

end PaperLib.Algebra.Filtration
