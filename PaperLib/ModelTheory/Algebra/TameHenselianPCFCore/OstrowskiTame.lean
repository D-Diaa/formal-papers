module

public import PaperLib.FieldTheory.Galois.ArtinSchreier
public import PaperLib.RingTheory.Henselian.Valuation
public import PaperLib.RingTheory.Valuation.Defectless
public import PaperLib.RingTheory.Valuation.Ramification.Ostrowski
public import PaperLib.RingTheory.Valuation.TameField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.NumberTheory.Wilson
import Mathlib.Order.Zorn

/-!
# Ostrowski Defect Reduction, Artin–Schreier / Kummer Criteria, and Coefficient Fields

This module proves the core algebraic theory for tame Henselian valued fields under standard
Lean axioms:

1. **Ostrowski defect reduction**: Henselian valuation subrings of residue characteristic `0` are
   defectless, and in residue characteristic `p > 0` over a perfect field `K`, defectlessness
   reduces via Sylow `p`-subgroups to degree-`p` Galois extensions of finite extensions of `K`.
2. **Artin–Schreier and Kummer-`λ^p` criteria**: For a Henselian valuation subring with perfect
   residue field of characteristic `p` and `p`-divisible value group, vanishing of the Henselian
   defect across all degree-`p` Galois extensions is equivalent to the additive Artin–Schreier
   solvability condition modulo `O` (in equal characteristic `p`) and to the multiplicative
   Kummer-`λ^p` solvability condition modulo `O` (in mixed characteristic `(0, p)` when `ζ_p ∈ F`).
3. **Equal-characteristic coefficient field lifting**: Every Henselian valuation subring of equal
   characteristic over a perfect field admits a coefficient subfield `k₀ ⊆ A` mapping isomorphically
   onto `IsLocalRing.ResidueField A`.
4. **Concrete witnesses**: Positive tame witnesses on Hahn series fields over `ℚ`, `ZMod 2`, and
   `AlgebraicClosure (ZMod 2)`, together with a negative witness on `HahnSeries ℤ (ZMod 2)`.
-/

public section

universe u v

open ValuationSubring

namespace PaperLib.ValuationSubring

open Polynomial IsLocalRing

section OstrowskiReduction

/-- Every Henselian valuation subring with residue field of characteristic zero is defectless. -/
theorem isDefectless_of_charZero_residueField {K : Type u} [Field K]
    (A : ValuationSubring K) [HenselianLocalRing A] [CharZero (ResidueField A)] :
    A.IsDefectless :=
  (isDefectless_iff_henselianDefect_eq_one A).mpr fun L _ _ _ ↦
    henselianDefect_eq_one_of_charZero (A.comap_algebraicExtension (L := L))

/-- Tower transitivity of the unique Henselian algebraic extension of a valuation subring. -/
theorem algebraicExtension_algebraicExtension {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [Algebra.IsAlgebraic K L] [Algebra.IsAlgebraic L M] [Algebra.IsAlgebraic K M]
    (A : ValuationSubring K) [HenselianLocalRing A] :
    (A.algebraicExtension L).algebraicExtension M = A.algebraicExtension M := by
  rw [eq_algebraicExtension_iff]; ext x
  rw [ValuationSubring.mem_comap, IsScalarTower.algebraMap_apply K L M]
  change algebraMap K L x ∈ ((A.algebraicExtension L).algebraicExtension M).comap (algebraMap L M)
    ↔ x ∈ A
  rw [comap_algebraicExtension]; exact SetLike.ext_iff.mp (comap_algebraicExtension (L := L) A) x

private lemma henselianDefect_eq_of_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    {A₁ A₂ : ValuationSubring K} {B₁ B₂ : ValuationSubring L}
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    (h₁ : B₁.comap (algebraMap K L) = A₁) (h₂ : B₂.comap (algebraMap K L) = A₂) :
    henselianDefect h₁ = henselianDefect h₂ := by subst hA; subst hB; rfl

/-- If the residue characteristic `p` does not divide `[L : K]`, then the Henselian defect of
`L / K` is `1`. -/
theorem henselianDefect_eq_one_of_not_dvd_finrank {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (A : ValuationSubring K) [HenselianLocalRing A]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField A) p] (hdvd : ¬ p ∣ Module.finrank K L) :
    henselianDefect (A.comap_algebraicExtension (L := L)) = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := exists_henselianDefect_eq_pow_ringExpChar (A.comap_algebraicExtension (L := L))
  have : ExpChar (ResidueField A) p := ExpChar.prime hp
  rw [ringExpChar.eq (ResidueField A) p] at hk
  have hdiv : henselianDefect (A.comap_algebraicExtension (L := L)) ∣ Module.finrank K L :=
    ⟨_, by rw [← mul_assoc]; exact finrank_eq_henselianDefect_mul _⟩
  cases k with
  | zero => simpa using hk
  | succ m => exact absurd (dvd_trans (dvd_pow_self p m.succ_ne_zero) (hk ▸ hdiv)) hdvd

private lemma henselianDefect_eq_one_of_isGalois_prime_pow {K : Type u} [Field K]
    (A : ValuationSubring K) [HenselianLocalRing A] (p : ℕ) [Fact p.Prime]
    (hdeg : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
      (M : Type u) [Field M] [Algebra L M] [FiniteDimensional L M] [IsGalois L M],
      Module.finrank L M = p →
      henselianDefect ((A.algebraicExtension L).comap_algebraicExtension (L := M)) = 1) :
    ∀ k : ℕ, ∀ (E : Type u) [Field E] [Algebra K E] [FiniteDimensional K E]
      (N : Type u) [Field N] [Algebra K N] [Algebra E N] [IsScalarTower K E N]
      [FiniteDimensional E N] [IsGalois E N],
      Module.finrank E N = p ^ k →
      henselianDefect ((A.algebraicExtension E).comap_algebraicExtension (L := N)) = 1 := by
  intro k; induction k with
  | zero =>
    intro E _ _ _ N _ _ _ _ _ _ hfin
    have hmul := finrank_eq_henselianDefect_mul
      ((A.algebraicExtension E).comap_algebraicExtension (L := N))
    rw [hfin, pow_zero] at hmul
    exact Nat.eq_one_of_mul_eq_one_right (Nat.eq_one_of_mul_eq_one_right hmul.symm)
  | succ m ih =>
    intro E _ _ _ N _ _ _ _ _ _ hfin
    have hp : p.Prime := Fact.out
    have hcardG : Nat.card (N ≃ₐ[E] N) = p ^ (m + 1) := by rw [IsGalois.card_aut_eq_finrank, hfin]
    obtain ⟨H, hHcard⟩ := Sylow.exists_subgroup_card_pow_prime p
      (hcardG ▸ pow_dvd_pow p (Nat.le_succ m))
    have hHidx : H.index = p := mul_left_cancel₀ (pow_ne_zero m hp.ne_zero) <| by
      have hmul := Subgroup.card_mul_index H; rwa [hHcard, hcardG, pow_succ] at hmul
    have hminFac : (p ^ (m + 1)).minFac = p := by
      have hpr := Nat.minFac_prime (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m)).ne'
      exact ((hp.dvd_iff_eq hpr.ne_one).mp (hpr.dvd_of_dvd_pow (Nat.minFac_dvd _))).symm
    have : H.Normal := Subgroup.normal_of_index_eq_minFac_card (hHidx.trans (hcardG ▸ hminFac).symm)
    let M : IntermediateField E N := IntermediateField.fixedField H
    have : FiniteDimensional E M := Module.Finite.of_injective
      (IsScalarTower.toAlgHom E M N).toLinearMap (algebraMap M N).injective
    have : FiniteDimensional M N := Module.Finite.right E M N
    have hfinMN : Module.finrank M N = p ^ m := by
      rw [IntermediateField.finrank_fixedField_eq_card, hHcard]
    have hfinEM : Module.finrank E M = p := mul_right_cancel₀ (pow_ne_zero m hp.ne_zero) <| by
      have hmul := Module.finrank_mul_finrank E M N; rw [hfin, hfinMN, pow_succ] at hmul; linarith
    have : IsGalois E M := IsGalois.of_fixedField_normal_subgroup H
    have : IsGalois M N := IsGalois.tower_top_of_isGalois E M N
    have : IsScalarTower K M N := IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply K E M x, ← IsScalarTower.algebraMap_apply E M N,
        ← IsScalarTower.algebraMap_apply K E N]
    have : FiniteDimensional K M := Module.Finite.trans E M
    have : FiniteDimensional K N := Module.Finite.trans E N
    have hB : (A.algebraicExtension E).algebraicExtension M = A.algebraicExtension M :=
      algebraicExtension_algebraicExtension A
    have hC : (A.algebraicExtension E).algebraicExtension N =
        (A.algebraicExtension M).algebraicExtension N := by
      rw [algebraicExtension_algebraicExtension, algebraicExtension_algebraicExtension]
    have hBC : ((A.algebraicExtension E).algebraicExtension N).comap (algebraMap M N) =
        (A.algebraicExtension E).algebraicExtension M := by
          rw [hB, hC]; exact comap_algebraicExtension _
    rw [henselianDefect_tower (A := A.algebraicExtension E)
        ((A.algebraicExtension E).comap_algebraicExtension (L := M)) hBC
        ((A.algebraicExtension E).comap_algebraicExtension (L := N)),
      hdeg E M hfinEM, henselianDefect_eq_of_eq hB hC hBC
        ((A.algebraicExtension M).comap_algebraicExtension (L := N)),
      ih M N hfinMN, mul_one]

/-- **Ostrowski defect reduction to degree-`p` Galois extensions.**
For a Henselian valuation subring `A ⊆ K` over a perfect field `K` with residue characteristic
`p > 0`, `A` is defectless if and only if every degree-`p` Galois extension `M / L` of every
finite extension `L / K` has Henselian defect `1`. -/
theorem isDefectless_iff_forall_prime_deg_galois {K : Type u} [Field K]
    (A : ValuationSubring K) [HenselianLocalRing A] [PerfectField K]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField A) p] :
    A.IsDefectless ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
        (M : Type u) [Field M] [Algebra L M] [FiniteDimensional L M] [IsGalois L M],
        Module.finrank L M = p →
        henselianDefect ((A.algebraicExtension L).comap_algebraicExtension (L := M)) = 1 := by
  refine ⟨fun hA L _ _ _ M _ _ _ _ _ ↦
    (isDefectless_iff_henselianDefect_eq_one (A.algebraicExtension L)).mp
      (isDefectless_algebraicExtension hA) M, fun hdeg ↦ ?_⟩
  rw [isDefectless_iff_henselianDefect_eq_one]; intro L _ _ _
  let L' : IntermediateField K (AlgebraicClosure L) :=
    (IsScalarTower.toAlgHom K L (AlgebraicClosure L)).fieldRange
  have : FiniteDimensional K L' := Module.Finite.of_surjective
    ((IsScalarTower.toAlgHom K L (AlgebraicClosure L)).rangeRestrict.toLinearMap)
    (fun y ↦ by obtain ⟨x, hx⟩ := y.2; exact ⟨x, Subtype.ext hx⟩)
  let N := IntermediateField.normalClosure K L' (AlgebraicClosure L)
  have : IsGalois K N := ⟨⟩
  have hN : henselianDefect (A.comap_algebraicExtension (L := N)) = 1 := by
    let P : Sylow p (N ≃ₐ[K] N) := Classical.arbitrary _
    let E : IntermediateField K N := IntermediateField.fixedField P.toSubgroup
    have : FiniteDimensional K E := Module.Finite.of_injective
      (IsScalarTower.toAlgHom K E N).toLinearMap (algebraMap E N).injective
    have : FiniteDimensional E N := Module.Finite.right K E N
    have : IsGalois E N := IsGalois.tower_top_of_isGalois K E N
    have hfinEN : Module.finrank E N = Nat.card P.toSubgroup :=
      IntermediateField.finrank_fixedField_eq_card P.toSubgroup
    have hfinKE : Module.finrank K E = P.toSubgroup.index := by
      have h1 := Module.finrank_mul_finrank K E N; have h2 := Subgroup.card_mul_index P.toSubgroup
      rw [hfinEN, ← IsGalois.card_aut_eq_finrank K N] at h1
      exact mul_left_cancel₀ (Nat.card_pos (α := P.toSubgroup)).ne' (by linarith)
    obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
    have hEN_eq : (A.algebraicExtension E).algebraicExtension N = A.algebraicExtension N :=
      algebraicExtension_algebraicExtension A
    have hBC : (A.algebraicExtension N).comap (algebraMap E N) = A.algebraicExtension E := by
      rw [← hEN_eq]; exact comap_algebraicExtension _
    rw [henselianDefect_tower (A := A) (A.comap_algebraicExtension (L := E)) hBC
        (A.comap_algebraicExtension (L := N)),
      henselianDefect_eq_one_of_not_dvd_finrank A p (hfinKE ▸ P.not_dvd_index),
      henselianDefect_eq_of_eq rfl hEN_eq.symm hBC
        ((A.algebraicExtension E).comap_algebraicExtension (L := N)),
      henselianDefect_eq_one_of_isGalois_prime_pow A p hdeg k E N (hfinEN.trans hk), mul_one]
  let fLN : L →ₐ[K] N :=
    (IsScalarTower.toAlgHom K L (AlgebraicClosure L)).codRestrict N.toSubalgebra
    (fun x ↦ IntermediateField.le_normalClosure L' ⟨x, rfl⟩)
  let : Algebra L N := fLN.toRingHom.toAlgebra
  have : IsScalarTower K L N := IsScalarTower.of_algebraMap_eq fun x ↦
    Subtype.ext (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) x)
  have : FiniteDimensional L N := Module.Finite.right K L N
  have hBC : (A.algebraicExtension N).comap (algebraMap L N) = A.algebraicExtension L := by
    rw [← algebraicExtension_algebraicExtension A (L := L) (M :=
      N)]; exact comap_algebraicExtension _
  exact Nat.eq_one_of_mul_eq_one_right
    (hN ▸ henselianDefect_tower (A := A) (A.comap_algebraicExtension (L := L)) hBC
      (A.comap_algebraicExtension (L := N))).symm

end OstrowskiReduction

section ArtinSchreierKummer

/-- A `p`-divisible value group remains `p`-divisible after passing to any finite algebraic
extension of a Henselian valued field. -/
theorem isPDivisibleValueGroup_algebraicExtension {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (A : ValuationSubring K) [HenselianLocalRing A]
    {p : ℕ} (hp : p ≠ 0) (hpdiv : A.IsPDivisibleValueGroup p) :
    (A.algebraicExtension L).IsPDivisibleValueGroup p := by
  let hAB := A.comap_algebraicExtension (L := L)
  let H := (mapValueGroupUnits hAB).range
  have : Finite ((A.algebraicExtension L).ValueGroupˣ ⧸ H) := finite_valueGroup_quotient hAB
  have hH_div : ∀ h ∈ H, ∃ h' ∈ H, h' ^ p = h := by
    rintro h ⟨g, rfl⟩; obtain ⟨g', hg'⟩ := hpdiv g
    exact ⟨mapValueGroupUnits hAB g', ⟨g', rfl⟩, by rw [← map_pow, hg']⟩
  have hinj : Function.Injective
      (fun q : (A.algebraicExtension L).ValueGroupˣ ⧸ H ↦ q ^ p) := fun q₁ q₂ ↦
    QuotientGroup.induction_on q₁ fun g₁ ↦ QuotientGroup.induction_on q₂ fun g₂ hq' ↦ by
      rw [QuotientGroup.eq]
      obtain ⟨h', hh'H, hh'⟩ := hH_div _ (show (g₁⁻¹ * g₂) ^ p ∈ H by
        simpa [mul_pow, inv_pow] using QuotientGroup.eq.mp hq')
      have heq : g₁⁻¹ * g₂ = h' := by
        by_contra hne; rcases lt_or_gt_of_ne hne with h | h
        · exact (pow_lt_pow_left' hp h).ne hh'.symm
        · exact (pow_lt_pow_left' hp h).ne' hh'.symm
      exact heq ▸ hh'H
  intro g
  obtain ⟨q, hq⟩ := (Finite.surjective_of_injective hinj) (QuotientGroup.mk g)
  refine QuotientGroup.induction_on q (fun g' hq' ↦ ?_) hq
  obtain ⟨h', _, hh'⟩ := hH_div _ (QuotientGroup.eq.mp hq')
  exact ⟨g' * h', by rw [mul_pow, hh', mul_inv_cancel_left]⟩

private lemma extRamificationIndex_eq_one_of_isPDivisible_of_finrank_eq {F M : Type*}
    [Field F] [Field M] [Algebra F M] [FiniteDimensional F M]
    (O : ValuationSubring F) [HenselianLocalRing O] {p : ℕ} [Fact p.Prime]
    (hpdiv : O.IsPDivisibleValueGroup p) (hfin : Module.finrank F M = p) :
    extRamificationIndex (O.comap_algebraicExtension (L := M)) = 1 := by
  have hp : p.Prime := Fact.out
  let hOM := O.comap_algebraicExtension (L := M)
  rw [extRamificationIndex_eq_one_iff_surjective]; intro γ
  have hfin_eq := finrank_eq_henselianDefect_mul hOM; rw [hfin] at hfin_eq
  obtain ⟨m, hm⟩ : extRamificationIndex hOM ∣ p :=
    ⟨henselianDefect hOM * inertiaDegree hOM, by rw [hfin_eq]; ring⟩
  have hpow_idx : (QuotientGroup.mk (s := (mapValueGroupUnits hOM).range) γ) ^
      (mapValueGroupUnits hOM).range.index = 1 := by
    have : Finite ((O.algebraicExtension M).ValueGroupˣ ⧸ (mapValueGroupUnits hOM).range) :=
      finite_valueGroup_quotient hOM
    have := Fintype.ofFinite
      ((O.algebraicExtension M).ValueGroupˣ ⧸ (mapValueGroupUnits hOM).range)
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
  have hmem_pow : γ ^ p ∈ (mapValueGroupUnits hOM).range :=
    (QuotientGroup.eq_one_iff _).mp (by
      simpa using (show (QuotientGroup.mk (s := (mapValueGroupUnits hOM).range) γ) ^ p = 1 by
        rw [hm, pow_mul, extRamificationIndex_def hOM, hpow_idx, one_pow]))
  obtain ⟨δ, hδ⟩ := hmem_pow; obtain ⟨δ', hδ'⟩ := hpdiv δ; refine ⟨δ', ?_⟩
  have hpow : (mapValueGroupUnits hOM δ') ^ p = γ ^ p := by rw [← map_pow, hδ', hδ]
  by_contra hne; rcases lt_or_gt_of_ne hne with h | h
  · exact (pow_lt_pow_left' hp.ne_zero h).ne hpow
  · exact (pow_lt_pow_left' hp.ne_zero h).ne' hpow

private lemma hensel_lift_of_residue_root {F : Type*} [Field F] (O : ValuationSubring F)
    [HenselianLocalRing O] (f : O[X]) (a₀ : O)
    (heval : residue O (f.eval a₀) = 0) (hderiv : residue O (f.derivative.eval a₀) ≠ 0) :
    ∃ a : O, f.IsRoot a ∧ residue O a = residue O a₀ := by
  have heq1 : O.valuation ((f.derivative.eval a₀ : O) : F) = 1 :=
    (O.valuation_eq_one_iff _).mp
      (notMem_maximalIdeal.mp fun h ↦ hderiv ((residue_eq_zero_iff _).mpr h))
  obtain ⟨a, ⟨hroot, hball⟩, _⟩ := O.existsUnique_isRoot_valuation_sub_lt f a₀
    (by rw [heq1, one_pow]; exact (O.valuation_lt_one_iff _).mp ((residue_eq_zero_iff _).mp heval))
  refine ⟨a, hroot, sub_eq_zero.mp ?_⟩
  rw [heq1] at hball
  simpa [map_sub] using (residue_eq_zero_iff (a - a₀)).mpr
    ((O.valuation_lt_one_iff (a - a₀)).mpr hball)

private def shiftEquiv {p : ℕ} (hp : p.Prime) : Fin p ≃ Fin p where
  toFun j := ⟨((j : ℕ) + 1) % p, Nat.mod_lt _ hp.pos⟩
  invFun j := ⟨((j : ℕ) + (p - 1)) % p, Nat.mod_lt _ hp.pos⟩
  left_inv j := Fin.ext <| by
    dsimp only; have hj := j.isLt; have hp1 := hp.one_lt
    rw [Nat.mod_add_mod, show (j : ℕ) + 1 + (p - 1) = (j : ℕ) + p by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  right_inv j := Fin.ext <| by
    dsimp only; have hj := j.isLt; have hp1 := hp.one_lt
    rw [Nat.mod_add_mod, show (j : ℕ) + (p - 1) + 1 = (j : ℕ) + p by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma algEquiv_pow_succ_mod {k E : Type*} [Field k] [Field E] [Algebra k E] {p : ℕ}
    {σ : E ≃ₐ[k] E} (hord : orderOf σ = p) (w : E) (j : Fin p) :
    σ ((σ ^ (j : ℕ)) w) = (σ ^ (((j : ℕ) + 1) % p)) w := by
  change (σ * σ ^ (j : ℕ)) w = _; rw [← pow_succ']
  by_cases hlast : (j : ℕ) + 1 = p
  · rw [hlast, Nat.mod_self, ← hord, pow_orderOf_eq_one, pow_zero]
  · rw [Nat.mod_eq_of_lt (lt_of_le_of_ne j.isLt hlast)]

private lemma pow_algEquiv_inj {k E : Type*} [Field k] [Field E] [Algebra k E] {p : ℕ}
    {σ : E ≃ₐ[k] E} (hord : orderOf σ = p) :
    Function.Injective (fun j : Fin p ↦ (σ ^ (j : ℕ)).toAlgHom) := fun i j hij ↦ by
  have hpow := AlgEquiv.coe_toAlgHom_injective hij
  by_contra hne
  have hlt : ∀ a b : Fin p, (a : ℕ) < (b : ℕ) → σ ^ (a : ℕ) = σ ^ (b : ℕ) → False :=
    fun a b hab h ↦ by
      have h1 : σ ^ ((b : ℕ) - (a : ℕ)) = 1 := by
        rw [show (b : ℕ) = ((b : ℕ) - (a : ℕ)) + (a : ℕ) by omega, pow_add] at h
        exact mul_right_cancel (h.symm.trans (one_mul _).symm)
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) (hord ▸ orderOf_dvd_of_pow_eq_one h1); omega
  rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with h | h
  · exact hlt i j h hpow
  · exact hlt j i h hpow.symm

private lemma exists_algebraMap_of_fixed_by_gen {k E : Type*} [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E] {σ : E ≃ₐ[k] E} (hgen : Subgroup.zpowers σ = ⊤)
    {x : E} (hfix : σ x = x) : ∃ c : k, algebraMap k E c = x := by
  have hpow : ∀ n : ℤ, (σ ^ n) x = x := fun n ↦ by
    induction n using Int.induction_on with
    | zero => simp
    | succ m ih => rw [zpow_add_one, AlgEquiv.mul_apply, hfix, ih]
    | pred m ih =>
      have hinv : σ⁻¹ x = x := σ.injective
        (by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hfix])
      rw [zpow_sub_one, AlgEquiv.mul_apply, hinv, ih]
  have hmem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[k] E)) := fun ⟨ρ, _⟩ ↦ by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top ρ); exact hpow n
  rw [IsGalois.fixedField_top] at hmem; exact IntermediateField.mem_bot.mp hmem

private lemma zpowers_eq_top_of_prime_finrank {k E : Type*} [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E] {p : ℕ} [Fact p.Prime] (hfin : Module.finrank k E = p)
    {σ : E ≃ₐ[k] E} (hσne : σ ≠ 1) : orderOf σ = p ∧ Subgroup.zpowers σ = ⊤ := by
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (E ≃ₐ[k] E) = p := by rw [IsGalois.card_aut_eq_finrank, hfin]
  have hord : orderOf σ = p := ((hp.dvd_iff_eq (fun h1 ↦ hσne (orderOf_eq_one_iff.mp h1))).mp
    (hcard ▸ orderOf_dvd_natCard σ)).symm
  exact ⟨hord, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])⟩

private lemma exists_galois_gen_of_prime_finrank {k E : Type*} [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E] {p : ℕ} [Fact p.Prime] (hfin : Module.finrank k E = p) :
    ∃ σ : E ≃ₐ[k] E, orderOf σ = p ∧ Subgroup.zpowers σ = ⊤ := by
  have hcard : Nat.card (E ≃ₐ[k] E) = p := by rw [IsGalois.card_aut_eq_finrank, hfin]
  have : IsCyclic (E ≃ₐ[k] E) := isCyclic_of_prime_card hcard
  obtain ⟨σ, hσgen⟩ := IsCyclic.exists_generator (α := E ≃ₐ[k] E)
  have htop : Subgroup.zpowers σ = ⊤ := _root_.eq_top_iff.mpr fun x _ ↦ hσgen x
  exact ⟨σ, by rw [← Nat.card_zpowers, htop, Subgroup.card_top, hcard], htop⟩

private lemma exists_additive_hilbert90 {k E : Type*} [Field k] [Field E] [Algebra k E]
    (p : ℕ) [Fact p.Prime] [CharP E p] (σ : E ≃ₐ[k] E) (hord : orderOf σ = p) :
    ∃ γ : E, σ γ = γ + 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ : ∃ u : E, ∑ j : Fin p, (σ ^ (j : ℕ)) u ≠ 0 := by
    by_contra hall; push Not at hall
    have hcomp := (linearIndependent_algHom_toLinearMap k E E).comp _ (pow_algEquiv_inj hord)
    have h0 : ∑ j : Fin p, (1 : E) • ((σ ^ (j : ℕ)).toAlgHom.toLinearMap) = 0 := by
      ext u; simpa [LinearMap.sum_apply] using hall u
    exact one_ne_zero (linearIndependent_iff'.mp hcomp Finset.univ _ h0 ⟨0, hp.pos⟩
      (Finset.mem_univ _))
  set t := ∑ j : Fin p, (σ ^ (j : ℕ)) u
  have hσt : σ t = t := by
    dsimp [t]; rw [map_sum]; simp_rw [algEquiv_pow_succ_mod hord]
    exact Fintype.sum_equiv (shiftEquiv hp) _ (fun j ↦ (σ ^ (j : ℕ)) u) (fun _ ↦ rfl)
  set v := u * t⁻¹
  have hv_sum : ∑ j : Fin p, (σ ^ (j : ℕ)) v = 1 := by
    have hpow_t : ∀ n : ℕ, (σ ^ n) t⁻¹ = t⁻¹ := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_inv₀, hσt]
    rw [← mul_inv_cancel₀ hu, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, hpow_t]
  refine ⟨- ∑ j : Fin p, ((j : ℕ) : E) * (σ ^ (j : ℕ)) v, ?_⟩
  have hdiff : σ (- ∑ j : Fin p, ((j : ℕ) : E) * (σ ^ (j : ℕ)) v) -
      (- ∑ j : Fin p, ((j : ℕ) : E) * (σ ^ (j : ℕ)) v) = 1 := by
    rw [map_neg, map_sum, sub_neg_eq_add]
    have h1 : ∑ j : Fin p, σ (((j : ℕ) : E) * (σ ^ (j : ℕ)) v) =
        ∑ m : Fin p, ((((m : ℕ) + (p - 1)) % p : ℕ) : E) * (σ ^ (m : ℕ)) v := by
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_natCast, algEquiv_pow_succ_mod hord]]
      exact Fintype.sum_equiv (shiftEquiv hp) _ _ fun j ↦ by
        simp only [shiftEquiv, Equiv.coe_fn_mk]; congr 2
        have hj := j.isLt; have hp1 := hp.one_lt
        rw [Nat.mod_add_mod, show (j : ℕ) + 1 + (p - 1) = (j : ℕ) + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    rw [h1, neg_add_eq_sub, ← Finset.sum_sub_distrib, ← hv_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← sub_mul]; suffices ((m : ℕ) : E) - ((((m : ℕ) + (p - 1)) % p : ℕ) : E) = 1 by
      rw [this, one_mul]
    have hm := m.isLt; have hp1 := hp.one_lt
    by_cases hm0 : (m : ℕ) = 0
    · rw [hm0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : p - 1 < p), Nat.cast_zero, zero_sub]
      have hsub : ((p - 1 : ℕ) : E) + 1 = (p : E) := by
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos]
      linear_combination -hsub - CharP.cast_eq_zero E p
    · rw [show ((m : ℕ) + (p - 1)) % p = (m : ℕ) - 1 by
        rw [show (m : ℕ) + (p - 1) = ((m : ℕ) - 1) + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
      have hsub : (((m : ℕ) - 1 : ℕ) : E) + 1 = ((m : ℕ) : E) := by
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
      linear_combination -hsub
  linear_combination hdiff

private lemma comap_algEquiv_algebraicExtension {F M : Type*} [Field F] [Field M] [Algebra F M]
    [Algebra.IsAlgebraic F M] (O : ValuationSubring F) [HenselianLocalRing O] (τ : M ≃ₐ[F] M) :
    (O.algebraicExtension M).comap τ.toRingEquiv.toRingHom = O.algebraicExtension M :=
  eq_of_comap_eq O (by
    ext x; change τ (algebraMap F M x) ∈ O.algebraicExtension M ↔ x ∈ O
    rw [τ.commutes]; exact SetLike.ext_iff.mp (O.comap_algebraicExtension (L := M)) x)
    (O.comap_algebraicExtension (L := M))

private lemma henselianDefect_eq_one_of_artinSchreier_residue {F M : Type*} [Field F] [Field M]
    [Algebra F M] [FiniteDimensional F M] (O : ValuationSubring F) [HenselianLocalRing O]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField O) p] (hfin : Module.finrank F M = p)
    (βb : ResidueField (O.algebraicExtension M)) (db : ResidueField O)
    (hroot : Polynomial.aeval βb (Polynomial.artinSchreier p db) = 0)
    (hno : ∀ yb : ResidueField O, yb ^ p - yb ≠ db) :
    henselianDefect (O.comap_algebraicExtension (L := M)) = 1 := by
  have hp : p.Prime := Fact.out
  let O' := O.algebraicExtension M; let hOM := O.comap_algebraicExtension (L := M)
  have : O.valuation.HasExtension O'.valuation :=
    (O.hasExtension_valuation_iff O').mpr (mem_extensions_iff.mpr hOM)
  have : FiniteDimensional (ResidueField O) (ResidueField O') := O.finiteDimensional_residueField O'
  have hmin : minpoly (ResidueField O) βb = Polynomial.artinSchreier p db :=
    (minpoly.eq_of_irreducible_of_monic ((Polynomial.irreducible_artinSchreier_iff p db).mpr hno)
      hroot (Polynomial.monic_artinSchreier hp.one_lt db)).symm
  have hle : p ≤ inertiaDegree hOM := by
    rw [inertiaDegree_eq_residueDegree hOM, residueDegree_def]
    have h1 := (IntermediateField.adjoin.finrank
      (Algebra.IsIntegral.isIntegral (R := ResidueField O) βb)).symm
    rw [hmin, Polynomial.natDegree_artinSchreier hp.one_lt] at h1
    exact h1 ▸ Submodule.finrank_le (IntermediateField.adjoin (ResidueField O) {βb}).toSubmodule
  have hde_le : henselianDefect hOM * extRamificationIndex hOM * p ≤ 1 * p := by
    rw [one_mul]
    exact (Nat.mul_le_mul_left _ hle).trans_eq (hfin ▸ finrank_eq_henselianDefect_mul hOM).symm
  exact Nat.eq_one_of_mul_eq_one_right (le_antisymm (Nat.le_of_mul_le_mul_right hde_le hp.pos)
    (Nat.mul_pos (henselianDefect_pos hOM) (extRamificationIndex_pos hOM)))

private lemma exists_residue_artinSchreier_of_henselianDefect_eq_one {F M : Type*}
    [Field F] [Field M] [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
    (O : ValuationSubring F) [HenselianLocalRing O] (p : ℕ) [Fact p.Prime]
    [CharP (ResidueField O) p] [PerfectField (ResidueField O)]
    (hpdiv : O.IsPDivisibleValueGroup p) (hfin : Module.finrank F M = p)
    (hd : henselianDefect (O.comap_algebraicExtension (L := M)) = 1)
    (σ : M ≃ₐ[F] M) (hσne : σ ≠ 1) :
    let hOM := O.comap_algebraicExtension (L := M)
    let hσO := comap_algEquiv_algebraicExtension O σ
    ∃ (γb : ResidueField (O.algebraicExtension M)) (d : O),
      (residueFieldEquivOfRingEquiv σ.toRingEquiv hσO) γb = γb + 1 ∧
      γb ^ p - γb = residueFieldMap hOM (residue O d) := by
  classical
  have hp : p.Prime := Fact.out
  let O' := O.algebraicExtension M; let hOM := O.comap_algebraicExtension (L := M)
  have hτO : ∀ τ : M ≃ₐ[F] M, O'.comap τ.toRingEquiv.toRingHom = O' :=
    fun τ ↦ comap_algEquiv_algebraicExtension O τ
  have : O.valuation.HasExtension O'.valuation :=
    (O.hasExtension_valuation_iff O').mpr (mem_extensions_iff.mpr hOM)
  have : FiniteDimensional (ResidueField O) (ResidueField O') := O.finiteDimensional_residueField O'
  have hf_eq : Module.finrank (ResidueField O) (ResidueField O') = p := by
    have hmul := finrank_eq_henselianDefect_mul hOM
    rw [hfin, hd, extRamificationIndex_eq_one_of_isPDivisible_of_finrank_eq O hpdiv hfin,
      one_mul, one_mul, inertiaDegree_eq_residueDegree hOM, residueDegree_def] at hmul
    exact hmul.symm
  have halg_eq : algebraMap (ResidueField O) (ResidueField O') = residueFieldMap hOM := by
    ext x; obtain ⟨a, rfl⟩ := residue_surjective (R := O) x
    rw [ResidueField.algebraMap_residue, residueFieldMap_residue]; rfl
  have : CharP (ResidueField O') p :=
    (RingHom.charP_iff_charP (residueFieldMap hOM) p).mp inferInstance
  obtain ⟨βb, hβb_top⟩ := Field.exists_primitive_element (ResidueField O) (ResidueField O')
  obtain ⟨β, hβ⟩ := residue_surjective (R := O') βb
  let P_O' : O'[X] :=
    ∏ τ : M ≃ₐ[F] M, (X - C (⟨τ (β : M), (SetLike.ext_iff.mp (hτO τ) _).mpr β.2⟩ : O'))
  let P_M : M[X] := P_O'.map O'.subtype
  have hP_M : P_M = ∏ τ : M ≃ₐ[F] M, (X - C (τ (β : M))) := by
    simp [P_M, P_O', Polynomial.map_prod]
  have hP_coeff_F : ∀ i : ℕ, ∃ c : F, algebraMap F M c = P_M.coeff i := fun i ↦ by
    have hmem : P_M.coeff i ∈ IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[F] M)) :=
      fun ⟨ρ, _⟩ ↦ by
        have hfix : P_M.map (ρ : M →+* M) = P_M := by
          rw [hP_M, Polynomial.map_prod]
          simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          exact Fintype.prod_equiv (Equiv.mulLeft ρ) _ _ (fun τ ↦ by simp [AlgEquiv.mul_apply])
        simpa [Polynomial.coeff_map] using congrArg (fun q : M[X] ↦ q.coeff i) hfix
    rw [IsGalois.fixedField_top] at hmem; exact IntermediateField.mem_bot.mp hmem
  let P_O : O[X] := ∑ i ∈ Finset.range (P_M.natDegree + 1), Polynomial.monomial i
    ⟨(hP_coeff_F i).choose, (SetLike.ext_iff.mp hOM _).mp <| by
      change algebraMap F M (hP_coeff_F i).choose ∈ O'
      rw [(hP_coeff_F i).choose_spec, Polynomial.coeff_map]; exact (P_O'.coeff i).2⟩
  have hP_map : P_O.map ((algebraMap F M).comp O.subtype) = P_M := by
    ext i; rw [Polynomial.coeff_map]
    dsimp only [P_O]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hi
    · exact (hP_coeff_F i).choose_spec
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hP_deg : P_M.natDegree = p := by
    rw [hP_M, Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hfin]
  have hP_monic : P_M.Monic :=
    hP_M ▸ Polynomial.monic_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)
  have hinj_OM : Function.Injective ((algebraMap F M).comp O.subtype) :=
    (algebraMap F M).injective.comp Subtype.val_injective
  have hPO_deg : P_O.natDegree = p := by
    rw [← Polynomial.natDegree_map_eq_of_injective hinj_OM, hP_map, hP_deg]
  have hPO_monic : P_O.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]; apply hinj_OM
    rw [map_one, ← Polynomial.coeff_map, hP_map, hPO_deg, ← hP_deg]; exact hP_monic
  let P_k : (ResidueField O)[X] := P_O.map (residue O)
  have hPk_map : P_k.map (residueFieldMap hOM) =
      ∏ τ : M ≃ₐ[F] M, (X - C ((residueFieldEquivOfRingEquiv (τ : M ≃+* M) (hτO τ)) βb)) := by
    have hPO_O' : P_O.map (restrictAlgebraMap hOM) = P_O' :=
      Polynomial.map_injective O'.subtype Subtype.val_injective (by
        rw [Polynomial.map_map]; exact hP_map)
    have hcomm : (residueFieldMap hOM).comp (residue O) =
        (residue O').comp (restrictAlgebraMap hOM) :=
      RingHom.ext fun x ↦ residueFieldMap_residue hOM x
    dsimp [P_k]; rw [Polynomial.map_map, hcomm, ← Polynomial.map_map, hPO_O', Polynomial.map_prod]
    exact Finset.prod_congr rfl fun τ _ ↦ by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ← hβ,
        residueFieldEquivOfRingEquiv_residue]; rfl
  have h1_apply : (residueFieldEquivOfRingEquiv ((1 : M ≃ₐ[F] M) : M ≃+* M) (hτO 1)) βb = βb := by
    rw [← hβ, residueFieldEquivOfRingEquiv_residue]; rfl
  have hPk_root : Polynomial.aeval βb P_k = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, halg_eq, hPk_map, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : M ≃ₐ[F] M)) (by simp [h1_apply])
  have hmin_deg : (minpoly (ResidueField O) βb).natDegree = p := by
    have h1 := IntermediateField.adjoin.finrank
      (Algebra.IsIntegral.isIntegral (R := ResidueField O) βb)
    rw [hβb_top] at h1
    have h2 := IntermediateField.topEquiv.toLinearEquiv.finrank_eq.trans hf_eq; omega
  have hPk_eq_min : P_k = minpoly (ResidueField O) βb :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ResidueField O) βb))
      (hPO_monic.map (residue O)) (minpoly.dvd (ResidueField O) βb hPk_root)
      (by rw [hPO_monic.natDegree_map, hPO_deg, hmin_deg])
  have hPk_sep : P_k.Separable := by
    rw [hPk_eq_min]; exact Algebra.IsSeparable.isSeparable (ResidueField O) βb
  have hσb_ne_β : (residueFieldEquivOfRingEquiv (σ : M ≃+* M) (hτO σ)) βb ≠ βb := fun heq ↦ by
    have hnodup := Polynomial.nodup_roots (hPk_sep.map (f := residueFieldMap hOM))
    rw [hPk_map, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Polynomial.X_sub_C_ne_zero _)] at hnodup
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hnodup
    exact hσne ((Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp hnodup
      σ (Finset.mem_univ _) 1 (Finset.mem_univ _) (heq.trans h1_apply.symm))
  have : Polynomial.IsSplittingField (ResidueField O) (ResidueField O') P_k :=
    ⟨by rw [halg_eq, hPk_map]; exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _,
     by rw [_root_.eq_top_iff]; intro x _
        have htop : Algebra.adjoin (ResidueField O) {βb} = ⊤ := by
          rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
            (Algebra.IsAlgebraic.isAlgebraic (R := ResidueField O) βb), hβb_top]; rfl
        exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr
          ((Polynomial.mem_rootSet_of_ne (hPO_monic.map _).ne_zero).mpr hPk_root))
          (htop ▸ Algebra.mem_top)⟩
  have : Normal (ResidueField O) (ResidueField O') := Normal.of_isSplittingField P_k
  have : IsGalois (ResidueField O) (ResidueField O') := ⟨⟩
  let σb : ResidueField O' ≃ₐ[ResidueField O] ResidueField O' :=
    { residueFieldEquivOfRingEquiv (σ : M ≃+* M) (hτO σ) with
      commutes' := fun r ↦ by
        obtain ⟨a, rfl⟩ := residue_surjective (R := O) r
        rw [halg_eq, residueFieldMap_residue, RingEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe,
          RingEquiv.coe_toEquiv, residueFieldEquivOfRingEquiv_residue]
        exact congrArg (residue O') (Subtype.ext (σ.commutes (a : F))) }
  have hσb_ne' : σb ≠ 1 := fun h1 ↦ hσb_ne_β <| by
    simpa [σb] using congrArg (fun f : ResidueField O' ≃ₐ[ResidueField O] ResidueField O' ↦ f βb) h1
  obtain ⟨hord_σb, htop_zpowers⟩ := zpowers_eq_top_of_prime_finrank hf_eq hσb_ne'
  obtain ⟨γb, hγb⟩ := exists_additive_hilbert90 p σb hord_σb
  obtain ⟨d₀, hd₀⟩ := exists_algebraMap_of_fixed_by_gen (x := γb ^ p - γb) htop_zpowers
    (by rw [map_sub, map_pow, hγb, add_pow_char, one_pow]; ring)
  obtain ⟨d, rfl⟩ := residue_surjective (R := O) d₀
  exact ⟨γb, d, hγb, by rw [← halg_eq, hd₀]⟩

/-- **Artin–Schreier criterion for vanishing of defect in equal characteristic `p`.**
For a Henselian valuation subring `O ⊆ F` of equal characteristic `p > 0` with perfect residue field
and `p`-divisible value group, every degree-`p` Galois extension of `F` has Henselian defect `1`
if and only if every `c ∈ F` admits `x ∈ F` with `c - (x ^ p - x) ∈ O`. -/
theorem forall_prime_deg_galois_henselianDefect_eq_one_iff_artinSchreier
    {F : Type u} [Field F] (O : ValuationSubring F) [HenselianLocalRing O]
    (p : ℕ) [Fact p.Prime] [CharP F p] [CharP (ResidueField O) p]
    [PerfectField (ResidueField O)] (hpdiv : O.IsPDivisibleValueGroup p) :
    (∀ (M : Type u) [Field M] [Algebra F M] [FiniteDimensional F M] [IsGalois F M],
      Module.finrank F M = p →
      henselianDefect (O.comap_algebraicExtension (L := M)) = 1) ↔
    ∀ c : F, ∃ x : F, c - (x ^ p - x) ∈ O := by
  have hp : p.Prime := Fact.out
  constructor
  · intro hdef c
    by_cases hsol : ∃ x : F, x ^ p - x = c
    · obtain ⟨x, hx⟩ := hsol; exact ⟨x, by rw [hx, sub_self]; exact O.zero_mem⟩
    · push Not at hsol
      have : Fact (Irreducible (Polynomial.artinSchreier p c)) :=
        ⟨(Polynomial.irreducible_artinSchreier_iff p c).mpr hsol⟩
      let M := AdjoinRoot (Polynomial.artinSchreier p c)
      have : FiniteDimensional F M :=
        AdjoinRoot.finiteDimensional_artinSchreier_of_one_lt hp.one_lt c
      have : IsGalois F M := AdjoinRoot.isGalois_artinSchreier p c
      have hfin : Module.finrank F M = p := AdjoinRoot.finrank_artinSchreier p c
      have : CharP M p := (RingHom.charP_iff_charP (algebraMap F M) p).mp inferInstance
      let α : M := AdjoinRoot.root (Polynomial.artinSchreier p c)
      have hα_eq : α ^ p - α = algebraMap F M c :=
        (Polynomial.aeval_artinSchreier_eq_zero_iff p c α).mp
          (by rw [Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]; exact AdjoinRoot.eval₂_root _)
      have hα1 : Polynomial.aeval (α + 1) (Polynomial.artinSchreier p c) = 0 := by
        rw [Polynomial.aeval_artinSchreier_eq_zero_iff, add_pow_char, one_pow]
        linear_combination hα_eq
      let σHom :=
        AdjoinRoot.liftAlgHom (Polynomial.artinSchreier p c) (Algebra.ofId F M) (α + 1) hα1
      let σ : M ≃ₐ[F] M := AlgEquiv.ofBijective σHom
        ⟨σHom.injective, LinearMap.surjective_of_injective (f := σHom.toLinearMap) σHom.injective⟩
      have hσα : σ α = α + 1 := AdjoinRoot.liftAlgHom_root _ (Algebra.ofId F M) (α + 1) hα1
      have hσne : σ ≠ 1 := fun h1 ↦ by
        have := congrArg (fun f : M ≃ₐ[F] M ↦ f α) h1
        rw [hσα, AlgEquiv.one_apply] at this; simp at this
      obtain ⟨γb, d, hσγb, hγb_eq⟩ := exists_residue_artinSchreier_of_henselianDefect_eq_one
        O p hpdiv hfin (hdef M hfin) σ hσne
      let O' := O.algebraicExtension M; let hOM := O.comap_algebraicExtension (L := M)
      have hσO := comap_algEquiv_algebraicExtension O σ
      have : CharP O' p :=
        (CharP.charP_iff_prime_eq_zero hp).mpr (Subtype.ext (CharP.cast_eq_zero M p))
      have : CharP (ResidueField O') p :=
        (RingHom.charP_iff_charP (residueFieldMap hOM) p).mp inferInstance
      obtain ⟨γ₀, hγ₀⟩ := residue_surjective (R := O') γb
      obtain ⟨γ, hγ_root, hγ_res⟩ := hensel_lift_of_residue_root O'
        (Polynomial.artinSchreier p (restrictAlgebraMap hOM d)) γ₀
        (by rw [Polynomial.eval_artinSchreier, map_sub, map_sub, map_pow, hγ₀,
            ← residueFieldMap_residue hOM d, hγb_eq, sub_self])
        (by rw [Polynomial.derivative_artinSchreier, Polynomial.eval_neg, Polynomial.eval_one,
            map_neg, map_one]; exact neg_ne_zero.mpr one_ne_zero)
      have hγ_eq : (γ : M) ^ p - (γ : M) = algebraMap F M (d : F) := by
        simpa [coe_restrictAlgebraMap] using
          congrArg O'.subtype ((Polynomial.isRoot_artinSchreier_iff p _ γ).mp hγ_root)
      obtain ⟨m, hm⟩ := (Polynomial.aeval_artinSchreier_eq_zero_iff_exists_zmod p
        ((Polynomial.aeval_artinSchreier_eq_zero_iff p (d : F) (γ : M)).mpr hγ_eq)
        (σ (γ : M))).mp (by rw [Polynomial.aeval_artinSchreier_eq_zero_iff, ← map_pow,
          ← map_sub, hγ_eq, σ.commutes])
      have hm1 : m = 1 := by
        have hres_eq : residue O' ⟨σ (γ : M), (SetLike.ext_iff.mp hσO _).mpr γ.2⟩ =
            residue O' γ + (ZMod.cast m : ResidueField O') := by
          rw [show (⟨σ (γ : M), (SetLike.ext_iff.mp hσO _).mpr γ.2⟩ : O') =
              γ + (ZMod.cast m : O') from Subtype.ext (by
                change σ (γ : M) = (γ : M) + O'.subtype (ZMod.cast m : O')
                rw [RingHom.map_zmodCast O'.subtype m]; exact hm), map_add, RingHom.map_zmodCast]
        have hres_σ : residue O' ⟨σ (γ : M), (SetLike.ext_iff.mp hσO _).mpr γ.2⟩ = γb + 1 := by
          rw [← hσγb, ← hγ₀, ← hγ_res]
          exact (residueFieldEquivOfRingEquiv_residue σ.toRingEquiv hσO γ).symm
        rw [hres_σ, hγ_res, hγ₀] at hres_eq
        exact (ZMod.castHom (dvd_refl p) (ResidueField O')).injective <| by
          simp only [ZMod.castHom_apply, map_one]; exact (add_left_cancel hres_eq).symm
      obtain ⟨_, htop_zpowers⟩ := zpowers_eq_top_of_prime_finrank hfin hσne
      obtain ⟨x, hx⟩ := exists_algebraMap_of_fixed_by_gen (x := α - (γ : M)) htop_zpowers
        (by rw [map_sub, hσα, show σ (γ : M) = (γ : M) + 1 by simpa [hm1] using hm]; ring)
      refine ⟨x, ?_⟩
      rw [(algebraMap F M).injective (show algebraMap F M (c - (x ^ p - x)) =
        algebraMap F M (d : F) by
        rw [map_sub, map_sub, map_pow, hx, sub_pow_char]; linear_combination hγ_eq - hα_eq)]
      exact d.2
  · intro hAS M _ _ _ _ hfin
    obtain ⟨σ, hord_σ, htop_zpowers⟩ := exists_galois_gen_of_prime_finrank (p := p) hfin
    have : CharP M p := (RingHom.charP_iff_charP (algebraMap F M) p).mp inferInstance
    obtain ⟨α, hσα⟩ := exists_additive_hilbert90 p σ hord_σ
    obtain ⟨c, hc⟩ := exists_algebraMap_of_fixed_by_gen (x := α ^ p - α) htop_zpowers
      (by rw [map_sub, map_pow, hσα, add_pow_char, one_pow]; ring)
    obtain ⟨x, hxO⟩ := hAS c
    let d : O := ⟨c - (x ^ p - x), hxO⟩; let β : M := α - algebraMap F M x
    have hσβ : σ β = β + 1 := by dsimp [β]; rw [map_sub, hσα, σ.commutes]; ring
    have hβ_eq : β ^ p - β = algebraMap F M (d : F) := by
      dsimp [β, d]; rw [sub_pow_char, map_sub, map_sub, map_pow]; linear_combination -hc
    let O' := O.algebraicExtension M
    have hβO' : β ∈ O' := (mem_algebraicExtension_iff _).mpr
      ⟨Polynomial.artinSchreier p d, Polynomial.monic_artinSchreier hp.one_lt d, by
        rw [Polynomial.eval₂_artinSchreier]; change β ^ p - β - algebraMap F M (d : F) = 0
        rw [hβ_eq, sub_self]⟩
    have : CharP O p :=
      (CharP.charP_iff_prime_eq_zero hp).mpr (Subtype.ext (CharP.cast_eq_zero F p))
    refine henselianDefect_eq_one_of_artinSchreier_residue O p hfin
      (residue O' ⟨β, hβO'⟩) (residue O d) ?_ fun yb hyb ↦ ?_
    · rw [Polynomial.aeval_artinSchreier_eq_zero_iff, ResidueField.algebraMap_residue]
      change (residue O' ⟨β, hβO'⟩) ^ p - residue O' ⟨β, hβO'⟩ = residue O' (algebraMap O O' d)
      rw [← map_pow, ← map_sub]; exact congrArg (residue O') (Subtype.ext (by simpa using hβ_eq))
    · obtain ⟨y₀, rfl⟩ := residue_surjective (R := O) yb
      obtain ⟨y, hy_root, _⟩ := hensel_lift_of_residue_root O (Polynomial.artinSchreier p d) y₀
        (by rw [Polynomial.eval_artinSchreier, map_sub, map_sub, map_pow, hyb, sub_self])
        (by rw [Polynomial.derivative_artinSchreier, Polynomial.eval_neg, Polynomial.eval_one,
            map_neg, map_one]; exact neg_ne_zero.mpr one_ne_zero)
      have hy_eq : (y : F) ^ p - (y : F) = (d : F) := by
        simpa using congrArg O.subtype ((Polynomial.isRoot_artinSchreier_iff p d y).mp hy_root)
      obtain ⟨m, hm⟩ := (Polynomial.aeval_artinSchreier_eq_zero_iff_exists_zmod p
        (by simp [Polynomial.aeval_artinSchreier, hp.ne_zero] :
          Polynomial.aeval (0 : M) (Polynomial.artinSchreier p (0 : F)) = 0)
        (β - algebraMap F M (y : F))).mp (by
          rw [Polynomial.aeval_artinSchreier_eq_zero_iff, map_zero, sub_pow_char]
          have hyM : (algebraMap F M (y : F)) ^ p - algebraMap F M (y : F) =
              algebraMap F M (d : F) := by rw [← map_pow, ← map_sub, hy_eq]
          linear_combination hβ_eq - hyM)
      have hσ_diff : σ (β - algebraMap F M (y : F)) = β - algebraMap F M (y : F) := by
        rw [hm, zero_add]; exact RingHom.map_zmodCast (σ : M →+* M) m
      rw [map_sub, hσβ, σ.commutes] at hσ_diff; exact one_ne_zero (by linear_combination hσ_diff)

private lemma isPrimitiveRoot_prime_div_spec {F : Type*} [Field F] (O : ValuationSubring F)
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField O) p] {ζ : F} (hζ : IsPrimitiveRoot ζ p) :
    ∃ (hζO : ζ ∈ O) (hlO : ζ - 1 ∈ O) (huO : (p : F) / (ζ - 1) ^ (p - 1) ∈ O),
      residue O ⟨ζ, hζO⟩ = 1 ∧ residue O ⟨ζ - 1, hlO⟩ = 0 ∧
      residue O ⟨(p : F) / (ζ - 1) ^ (p - 1), huO⟩ = -1 := by
  have hp : p.Prime := Fact.out
  have hζO : ζ ∈ O := by
    rw [← O.valuation_le_one_iff]; by_contra hgt; push Not at hgt
    have hpow := one_lt_pow₀ hgt hp.ne_zero
    rw [← map_pow, hζ.pow_eq_one, map_one] at hpow; exact lt_irrefl _ hpow
  have hζres : residue O ⟨ζ, hζO⟩ = 1 := sub_eq_zero.mp <| eq_zero_of_pow_eq_zero (n := p) <| by
    rw [sub_pow_char, one_pow, ← map_pow, show (⟨ζ, hζO⟩ : O) ^ p =
      1 from Subtype.ext hζ.pow_eq_one,
      map_one, sub_self]
  have hlO : ζ - 1 ∈ O := O.sub_mem hζO O.one_mem
  have hlres : residue O ⟨ζ - 1, hlO⟩ = 0 := by
    change residue O (⟨ζ, hζO⟩ - 1) = 0; rw [map_sub, map_one, hζres, sub_self]
  have hlne : ζ - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.one_lt)
  have hphi_eq : (∑ k ∈ Finset.range p, (X : F[X]) ^ k) =
    ∏ k ∈ Finset.Ico 1 p, (X - C (ζ ^ k)) := by
    have hprod : (X ^ p - 1 : F[X]) = ∏ k ∈ Finset.range p, (X - C (ζ ^ k)) := by
      simpa [mul_one, map_one] using X_pow_sub_C_eq_prod hζ hp.pos (one_pow p)
    have hsplit : ∏ k ∈ Finset.range p, (X - C (ζ ^ k) : F[X]) =
        (X - 1) * ∏ k ∈ Finset.Ico 1 p, (X - C (ζ ^ k)) := by
      have := hp.one_lt
      rw [show Finset.range p = insert 0 (Finset.Ico 1 p) by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.prod_insert (by simp), pow_zero, map_one]
    exact mul_left_cancel₀ (by simpa using Polynomial.X_sub_C_ne_zero (1 : F))
      (by rw [mul_comm, geom_sum_mul, hprod, hsplit])
  have hp_eq : (p : F) = ∏ k ∈ Finset.Ico 1 p, (1 - ζ ^ k) := by
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_prod] using
      congrArg (Polynomial.eval (1 : F)) hphi_eq
  let uO : O := (-1 : O) ^ (p - 1) * ∏ k ∈ Finset.Ico 1 p, ∑ j ∈ Finset.range k, (⟨ζ, hζO⟩ : O) ^ j
  have huO_val : (uO : F) = (p : F) / (ζ - 1) ^ (p - 1) := by
    rw [eq_div_iff (pow_ne_zero _ hlne), show (uO : F) = (-1 : F) ^ (p - 1) *
        ∏ k ∈ Finset.Ico 1 p, ∑ j ∈ Finset.range k, ζ ^ j by simp [uO],
      mul_right_comm, ← mul_pow, neg_one_mul, neg_sub, show p - 1 = (Finset.Ico 1 p).card by simp,
      ← Finset.prod_const (1 - ζ), ← Finset.prod_mul_distrib, hp_eq]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [mul_comm, geom_sum_mul_neg]
  have huO : (p : F) / (ζ - 1) ^ (p - 1) ∈ O := huO_val ▸ uO.2
  refine ⟨hζO, hlO, huO, hζres, hlres, ?_⟩
  rw [show (⟨(p : F) / (ζ - 1) ^ (p - 1), huO⟩ : O) = uO from Subtype.ext huO_val.symm]
  simp only [uO, map_mul, map_pow, map_neg, map_one, map_prod, map_sum, hζres, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hp_succ : p = (p - 1) + 1 := by have := hp.pos; omega
  rw [← Nat.cast_prod, hp_succ, Finset.prod_Ico_id_eq_factorial, ← hp_succ,
    ← map_natCast (ZMod.castHom (dvd_refl p) (ResidueField O)), ZMod.wilsons_lemma p,
    map_neg, map_one]
  rcases hp.eq_two_or_odd with rfl | hodd
  · have h2 : (2 : ResidueField O) = 0 := CharP.cast_eq_zero (ResidueField O) 2
    have hneg1 : (-1 : ResidueField O) = 1 := by linear_combination -h2
    simp [hneg1]
  · rw [Even.neg_one_pow (⟨(p - 1) / 2, by omega⟩ : Even (p - 1)), one_mul]

private noncomputable def kummerPoly {F : Type*} [Field F] (O : ValuationSubring F)
    (p : ℕ) (lO uO d : O) : O[X] :=
  X ^ p + (∑ k ∈ Finset.Ico 2 p,
    C (((Nat.choose p k / p : ℕ) : O) * uO * lO ^ (k - 1)) * X ^ k) + C uO * X - C d

private lemma monic_kummerPoly {F : Type*} [Field F] (O : ValuationSubring F)
    {p : ℕ} (hp : 1 < p) (lO uO d : O) : (kummerPoly O p lO uO d).Monic := by
  dsimp [kummerPoly]
  have hdeg_sum : (∑ k ∈ Finset.Ico 2 p,
      C (((Nat.choose p k / p : ℕ) : O) * uO * lO ^ (k - 1)) * X ^ k).degree <
      (X ^ p : O[X]).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun k hk ↦
        lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _)
          (WithBot.coe_lt_coe.mpr (Finset.mem_Ico.mp hk).2))
  have hdeg1 : (X ^ p + ∑ k ∈ Finset.Ico 2 p,
      C (((Nat.choose p k / p : ℕ) : O) * uO * lO ^ (k - 1)) * X ^ k).degree =
      (p : WithBot ℕ) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg_sum, Polynomial.degree_X_pow]
  have hlt1 : (C uO * X : O[X]).degree < (X ^ p + ∑ k ∈ Finset.Ico 2 p,
      C (((Nat.choose p k / p : ℕ) : O) * uO * lO ^ (k - 1)) * X ^ k).degree := by
    rw [hdeg1]; exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le uO) (WithBot.coe_lt_coe.mpr hp)
  have hdeg2 : (X ^ p + (∑ k ∈ Finset.Ico 2 p,
      C (((Nat.choose p k / p : ℕ) : O) * uO * lO ^ (k - 1)) * X ^ k) + C uO * X).degree =
      (p : WithBot ℕ) := by rw [Polynomial.degree_add_eq_left_of_degree_lt hlt1, hdeg1]
  exact (((Polynomial.monic_X_pow p).add_of_left hdeg_sum).add_of_left hlt1).sub_of_left
    (hdeg2 ▸ lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Nat.zero_lt_of_lt hp)))

private lemma map_kummerPoly_residue {F : Type*} [Field F] (O : ValuationSubring F)
    {p : ℕ} (lO uO d : O) (hl : residue O lO = 0) (hu : residue O uO = -1) :
    (kummerPoly O p lO uO d).map (residue O) = Polynomial.artinSchreier p (residue O d) := by
  dsimp [kummerPoly]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum, hu]
  rw [Finset.sum_eq_zero fun k hk ↦ by
      have hk2 := (Finset.mem_Ico.mp hk).1
      rw [map_mul, map_pow, hl, zero_pow (by omega : k - 1 ≠ 0), mul_zero, map_zero, zero_mul],
    add_zero, Polynomial.artinSchreier_def, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]

private lemma eval_kummerPoly_mul {F M : Type*} [Field F] [Field M] [Algebra F M]
    (O : ValuationSubring F) {p : ℕ} [Fact p.Prime] {ζ : F}
    (lO uO d : O) (hl : (lO : F) = ζ - 1) (hlne : ζ - 1 ≠ 0)
    (hu : (uO : F) = (p : F) / (ζ - 1) ^ (p - 1)) (y : M) :
    Polynomial.eval₂ ((algebraMap F M).comp O.subtype) y (kummerPoly O p lO uO d) *
        (algebraMap F M (ζ - 1)) ^ p =
      (1 + algebraMap F M (ζ - 1) * y) ^ p -
        (1 + (algebraMap F M (ζ - 1)) ^ p * algebraMap F M (d : F)) := by
  have hp : p.Prime := Fact.out; have hp1 := hp.one_lt
  set l : M := algebraMap F M (ζ - 1)
  have hlM : l ≠ 0 := (_root_.map_ne_zero (algebraMap F M)).mpr hlne
  have huM : algebraMap F M (uO : F) * l ^ (p - 1) = (p : M) := by
    rw [hu, map_div₀, map_natCast, map_pow, div_mul_cancel₀ _ (pow_ne_zero _ hlM)]
  have hexp : (1 + l * y) ^ p = 1 + (p : M) * (l * y) +
      (∑ k ∈ Finset.Ico 2 p, (Nat.choose p k : M) * (l * y) ^ k) + (l * y) ^ p := by
    rw [add_comm 1 (l * y), add_pow, Finset.range_add_one,
      Finset.sum_insert Finset.notMem_range_self,
      show Finset.range p = insert 0 (insert 1 (Finset.Ico 2 p)) by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_zero, one_pow, Nat.choose_zero_right,
      Nat.choose_one_right, pow_one]
    simp_rw [mul_comm ((l * y) ^ _)]
    ring
  rw [hexp]; dsimp [kummerPoly]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_finsetSum, Polynomial.eval₂_natCast,
    RingHom.comp_apply, ValuationSubring.coe_subtype, map_mul, map_pow, map_natCast, hl]
  have hsum : (∑ k ∈ Finset.Ico 2 p,
      ((Nat.choose p k / p : ℕ) : M) * algebraMap F M (uO : F) * l ^ (k - 1) * y ^ k) * l ^ p =
      ∑ k ∈ Finset.Ico 2 p, (Nat.choose p k : M) * (l * y) ^ k := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have ⟨hk2, hkp⟩ := Finset.mem_Ico.mp hk
    have hfac : p ∣ Nat.choose p k * k.factorial * (p - k).factorial := by
      rw [Nat.choose_mul_factorial_mul_factorial hkp.le]; exact Nat.dvd_factorial hp.pos le_rfl
    have hdvd : p ∣ Nat.choose p k :=
      (hp.dvd_mul.mp ((hp.dvd_mul.mp hfac).resolve_right
        (hp.dvd_factorial.not.mpr (by omega)))).resolve_right (hp.dvd_factorial.not.mpr (by omega))
    have hpow : l ^ (k - 1) * l ^ p = l ^ (p - 1) * l ^ k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc _ = ((Nat.choose p k / p : ℕ) : M) * algebraMap F M (uO : F) *
          (l ^ (k - 1) * l ^ p) * y ^ k := by ring
      _ = ((Nat.choose p k / p : ℕ) : M) * (algebraMap F M (uO : F) * l ^ (p - 1)) *
          (l ^ k * y ^ k) := by rw [hpow]; ring
      _ = (Nat.choose p k : M) * (l * y) ^ k := by
          rw [huM, ← Nat.cast_mul, Nat.div_mul_cancel hdvd, mul_pow]
  have hlin : algebraMap F M (uO : F) * y * l ^ p = (p : M) * (l * y) := by
    rw [show l ^ p = l ^ (p - 1) * l by rw [← pow_succ, Nat.sub_add_cancel hp.pos]]
    calc _ = (algebraMap F M (uO : F) * l ^ (p - 1)) * (l * y) := by ring
      _ = (p : M) * (l * y) := by rw [huM]
  calc _ = y ^ p * l ^ p + (∑ k ∈ Finset.Ico 2 p,
          ((Nat.choose p k / p : ℕ) : M) * algebraMap F M (uO : F) * l ^ (k - 1) * y ^ k) * l ^ p +
          algebraMap F M (uO : F) * y * l ^ p - algebraMap F M (d : F) * l ^ p := by
        simp only [l]; ring
    _ = (l * y) ^ p + (∑ k ∈ Finset.Ico 2 p, (Nat.choose p k : M) * (l * y) ^ k) +
          (p : M) * (l * y) - algebraMap F M (d : F) * l ^ p := by
        rw [hsum, hlin, mul_pow, mul_comm (l ^ p) (y ^ p)]
    _ = _ := by ring

private lemma exists_multiplicative_hilbert90 {F M : Type*} [Field F] [Field M] [Algebra F M]
    {p : ℕ} [Fact p.Prime] {ζ : F} (hζ : IsPrimitiveRoot ζ p) (σ : M ≃ₐ[F] M)
    (hord : orderOf σ = p) : ∃ α : M, α ≠ 0 ∧ σ α = algebraMap F M ζ * α := by
  have hp : p.Prime := Fact.out; set ζM : M := algebraMap F M ζ
  have hζM := hζ.map_of_injective (algebraMap F M).injective
  have hζ0 : ζM ≠ 0 := hζM.ne_zero hp.ne_zero
  obtain ⟨u, hu⟩ : ∃ u : M, ∑ j : Fin p, ζM⁻¹ ^ (j : ℕ) * (σ ^ (j : ℕ)) u ≠ 0 := by
    by_contra hall; push Not at hall
    have hcomp := (linearIndependent_algHom_toLinearMap F M M).comp _ (pow_algEquiv_inj hord)
    have h1 := linearIndependent_iff'.mp hcomp Finset.univ _
      (by ext u; simpa [LinearMap.sum_apply] using hall u) ⟨0, hp.pos⟩ (Finset.mem_univ _)
    simp at h1
  refine ⟨∑ j : Fin p, ζM⁻¹ ^ (j : ℕ) * (σ ^ (j : ℕ)) u, hu, ?_⟩
  have hσζ : σ ζM = ζM := σ.commutes ζ
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (shiftEquiv hp) _ _ fun j ↦ ?_
  simp only [shiftEquiv, Equiv.coe_fn_mk, map_mul, map_pow, map_inv₀, hσζ]
  rw [algEquiv_pow_succ_mod hord, ← mul_assoc]; congr 1
  by_cases hlast : (j : ℕ) + 1 = p
  · rw [hlast, Nat.mod_self, pow_zero, mul_one]
    have hpj : ζM⁻¹ ^ (j : ℕ) * ζM⁻¹ = 1 := by
      rw [← pow_succ, hlast, inv_pow, hζM.pow_eq_one, inv_one]
    calc ζM⁻¹ ^ (j : ℕ) = ζM⁻¹ ^ (j : ℕ) * (ζM⁻¹ * ζM) := by rw [inv_mul_cancel₀ hζ0, mul_one]
      _ = (ζM⁻¹ ^ (j : ℕ) * ζM⁻¹) * ζM := by ring
      _ = ζM := by rw [hpj, one_mul]
  · rw [Nat.mod_eq_of_lt (lt_of_le_of_ne j.isLt hlast), pow_succ', ← mul_assoc,
      mul_inv_cancel₀ hζ0, one_mul]

/-- **Kummer-`λ^p` criterion for vanishing of defect in mixed characteristic `(0, p)`.**
For a Henselian valuation subring `O ⊆ F` of mixed characteristic `(0, p)` with perfect residue
field, `p`-divisible value group, and a primitive `p`-th root of unity `ζ ∈ F`, every degree-`p`
Galois extension of `F` has Henselian defect `1` if and only if every `c ∈ Fˣ` admits `x ∈ Fˣ`
such that `(c * x ^ p - 1) / (ζ - 1) ^ p ∈ O`. -/
theorem forall_prime_deg_galois_henselianDefect_eq_one_iff_kummer
    {F : Type u} [Field F] (O : ValuationSubring F) [HenselianLocalRing O]
    (p : ℕ) [Fact p.Prime] [CharZero F] [CharP (ResidueField O) p]
    [PerfectField (ResidueField O)] (hpdiv : O.IsPDivisibleValueGroup p)
    {ζ : F} (hζ : IsPrimitiveRoot ζ p) :
    (∀ (M : Type u) [Field M] [Algebra F M] [FiniteDimensional F M] [IsGalois F M],
      Module.finrank F M = p →
      henselianDefect (O.comap_algebraicExtension (L := M)) = 1) ↔
    ∀ c : F, c ≠ 0 → ∃ x : F, x ≠ 0 ∧ (c * x ^ p - 1) / (ζ - 1) ^ p ∈ O := by
  have hp : p.Prime := Fact.out
  obtain ⟨hζO, hlO, huO, hζres, hlres, hures⟩ := isPrimitiveRoot_prime_div_spec O p hζ
  let lO : O := ⟨ζ - 1, hlO⟩; let uO : O := ⟨(p : F) / (ζ - 1) ^ (p - 1), huO⟩
  have hlne : ζ - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.one_lt)
  constructor
  · intro hdef c hc0
    by_cases hsol : ∃ y : F, y ^ p = c
    · obtain ⟨y, hy⟩ := hsol
      refine ⟨y⁻¹, inv_ne_zero (fun h0 ↦ hc0 (by rw [← hy, h0, zero_pow hp.ne_zero])), ?_⟩
      rw [inv_pow, hy, mul_inv_cancel₀ hc0, sub_self, zero_div]; exact O.zero_mem
    · push Not at hsol
      have hirr := irreducible_X_pow_sub_C_of_prime hp hsol
      have : Fact (Irreducible (X ^ p - C c : F[X])) := ⟨hirr⟩
      let M := AdjoinRoot (X ^ p - C c)
      have : FiniteDimensional F M :=
        Module.Finite.of_basis (AdjoinRoot.powerBasis hirr.ne_zero).basis
      have hfin : Module.finrank F M = p := by
        rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
          Polynomial.natDegree_X_pow_sub_C]
      let α : M := AdjoinRoot.root (X ^ p - C c)
      have hαp : α ^ p = algebraMap F M c := root_X_pow_sub_C_pow p c
      have hα0 : α ≠ 0 := root_X_pow_sub_C_ne_zero' hp.pos hc0
      have hζM := hζ.map_of_injective (algebraMap F M).injective
      have : Polynomial.IsSplittingField F M (X ^ p - C c) :=
        ⟨by rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
            exact X_pow_sub_C_splits_of_isPrimitiveRoot hζM hαp,
         by rw [_root_.eq_top_iff]; intro w _
            obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective w; rw [← AdjoinRoot.aeval_eq q]
            exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr <| by
              rw [Polynomial.mem_rootSet_of_ne hirr.ne_zero, Polynomial.aeval_def,
                AdjoinRoot.algebraMap_eq]
              exact AdjoinRoot.eval₂_root _) (Polynomial.aeval_mem_adjoin_singleton F α)⟩
      have : Normal F M := Normal.of_isSplittingField (X ^ p - C c)
      have : IsGalois F M := ⟨⟩
      have hαζ : Polynomial.aeval (algebraMap F M ζ * α) (X ^ p - C c) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_C, mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul, hαp, sub_self]
      let σHom := AdjoinRoot.liftAlgHom (X ^ p - C c) (Algebra.ofId F M) (algebraMap F M ζ * α) hαζ
      let σ : M ≃ₐ[F] M := AlgEquiv.ofBijective σHom
        ⟨σHom.injective, LinearMap.surjective_of_injective (f := σHom.toLinearMap) σHom.injective⟩
      have hσα : σ α = algebraMap F M ζ * α :=
        AdjoinRoot.liftAlgHom_root _ (Algebra.ofId F M) (algebraMap F M ζ * α) hαζ
      have hσne : σ ≠ 1 := fun h1 ↦ hζ.ne_one hp.one_lt <| (algebraMap F M).injective <| by
        have := congrArg (fun f : M ≃ₐ[F] M ↦ f α) h1; rw [hσα, AlgEquiv.one_apply] at this
        exact (mul_right_cancel₀ hα0 (by simpa using this)).trans (map_one _).symm
      obtain ⟨γb, d, hσγb, hγb_eq⟩ := exists_residue_artinSchreier_of_henselianDefect_eq_one
        O p hpdiv hfin (hdef M hfin) σ hσne
      let O' := O.algebraicExtension M; let hOM := O.comap_algebraicExtension (L := M)
      have hσO := comap_algEquiv_algebraicExtension O σ
      have : CharP (ResidueField O') p :=
        (RingHom.charP_iff_charP (residueFieldMap hOM) p).mp inferInstance
      obtain ⟨γ₀, hγ₀⟩ := residue_surjective (R := O') γb
      let g : O'[X] := (kummerPoly O p lO uO d).map (restrictAlgebraMap hOM)
      have hg_map : g.map (residue O') =
          Polynomial.artinSchreier p (residueFieldMap hOM (residue O d)) := by
        dsimp [g]; rw [Polynomial.map_map,
          show (residue O').comp (restrictAlgebraMap hOM) =
            (residueFieldMap hOM).comp (residue O) from
            RingHom.ext fun x ↦ (residueFieldMap_residue hOM x).symm,
          ← Polynomial.map_map, map_kummerPoly_residue O lO uO d hlres hures,
          Polynomial.map_artinSchreier]
      obtain ⟨γ, hγ_root, hγ_res⟩ := hensel_lift_of_residue_root O' g γ₀
        (by rw [← Polynomial.eval_map_apply, hg_map, Polynomial.eval_artinSchreier, hγ₀, hγb_eq,
          sub_self])
        (by rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, hg_map,
            Polynomial.derivative_artinSchreier, Polynomial.eval_neg, Polynomial.eval_one]
            exact neg_ne_zero.mpr one_ne_zero)
      let β : M := 1 + algebraMap F M (ζ - 1) * (γ : M)
      have hβp : β ^ p = algebraMap F M (1 + (ζ - 1) ^ p * (d : F)) := by
        have h0 := eval_kummerPoly_mul O lO uO d rfl hlne rfl (γ : M)
        have hroot_eval : Polynomial.eval₂ ((algebraMap F M).comp O.subtype) (γ : M)
            (kummerPoly O p lO uO d) = 0 := by
          have h1 : O'.subtype (g.eval γ) = 0 := by rw [hγ_root.eq_zero, map_zero]
          rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, Polynomial.eval₂_map] at h1
          have hcomp : (O'.subtype.comp (RingHom.id O')).comp (restrictAlgebraMap hOM) =
              (algebraMap F M).comp O.subtype := by ext x; rfl
          rw [hcomp] at h1; exact h1
        rw [hroot_eval, zero_mul] at h0
        have h1 : β ^ p = 1 + (algebraMap F M (ζ - 1)) ^ p * algebraMap F M (d : F) :=
          sub_eq_zero.mp h0.symm
        simpa [map_add, map_one, map_mul, map_pow] using h1
      have hβ0 : β ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow hp.ne_zero] at hβp
        have hres1 := congrArg (residue O) (Subtype.ext ((algebraMap F M).injective
          (hβp.symm.trans (map_zero _).symm)) : (1 + lO ^ p * d : O) = 0)
        rw [map_zero, map_add, map_one, map_mul, map_pow, hlres, zero_pow hp.ne_zero,
          zero_mul, add_zero] at hres1
        exact one_ne_zero hres1
      obtain ⟨m, hm_lt, hm_eq⟩ := hζM.eq_pow_of_pow_eq_one (ξ := σ β / β)
        (by rw [div_pow, ← map_pow, hβp, σ.commutes]; exact div_self (hβp ▸ pow_ne_zero p hβ0))
      have hσβ_eq : σ β = (algebraMap F M ζ) ^ m * β := by rw [hm_eq, div_mul_cancel₀ _ hβ0]
      have hm1 : m = 1 := by
        have hdiff_eq : σ (γ : M) - (γ : M) =
            (∑ j ∈ Finset.range m, (algebraMap F M ζ) ^ j) * β := by
          apply mul_left_cancel₀ ((_root_.map_ne_zero (algebraMap F M)).mpr hlne)
          have hlhs : algebraMap F M (ζ - 1) * (σ (γ : M) - (γ : M)) = σ β - β := by
            dsimp [β]; rw [map_add, map_one, map_mul, σ.commutes]; ring
          have hrhs : algebraMap F M (ζ - 1) *
              ((∑ j ∈ Finset.range m, (algebraMap F M ζ) ^ j) * β) =
              ((algebraMap F M ζ) ^ m - 1) * β := by
            rw [← mul_assoc, map_sub, map_one, mul_comm (algebraMap F M ζ - 1), geom_sum_mul]
          rw [hlhs, hrhs, hσβ_eq]; ring
        have hβO' : β ∈ O' := O'.add_mem _ _ O'.one_mem
          (O'.mul_mem _ _ ((SetLike.ext_iff.mp hOM _).mpr hlO) γ.2)
        have hβ_res : residue O' ⟨β, hβO'⟩ = 1 := by
          rw [show (⟨β, hβO'⟩ : O') = 1 + restrictAlgebraMap hOM lO * γ from Subtype.ext rfl,
            map_add, map_one, map_mul, ← residueFieldMap_residue hOM lO, hlres, map_zero,
            zero_mul, add_zero]
        have hsum_O' : (∑ j ∈ Finset.range m, (algebraMap F M ζ) ^ j) ∈ O' :=
          O'.sum_mem fun j _ ↦ O'.pow_mem ((SetLike.ext_iff.mp hOM _).mpr hζO) j
        have hsum_res : residue O' ⟨_, hsum_O'⟩ = (m : ResidueField O') := by
          have hζ_res' : residue O' (restrictAlgebraMap hOM ⟨ζ, hζO⟩) = 1 := by
            rw [← residueFieldMap_residue hOM ⟨ζ, hζO⟩, hζres, map_one]
          rw [show (⟨_, hsum_O'⟩ : O') = ∑ j ∈ Finset.range m, (restrictAlgebraMap hOM ⟨ζ, hζO⟩) ^ j
            from Subtype.ext (by simp [coe_restrictAlgebraMap]), map_sum]
          simp only [map_pow, hζ_res', one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one]
        have hσγ_O' : σ (γ : M) ∈ O' := (SetLike.ext_iff.mp hσO _).mpr γ.2
        have hres_lhs : residue O' (⟨σ (γ : M), hσγ_O'⟩ - γ) = 1 := by
          rw [map_sub, show residue O' ⟨σ (γ : M), hσγ_O'⟩ = γb + 1 by
            rw [← hσγb, ← hγ₀, ← hγ_res]
            exact (residueFieldEquivOfRingEquiv_residue σ.toRingEquiv hσO γ).symm, hγ_res,
              hγ₀]; ring
        have hres_rhs : residue O' (⟨σ (γ : M), hσγ_O'⟩ - γ) = (m : ResidueField O') := by
          rw [show (⟨σ (γ : M), hσγ_O'⟩ - γ : O') =
            ⟨_, hsum_O'⟩ * ⟨β, hβO'⟩ from Subtype.ext hdiff_eq,
            map_mul, hsum_res, hβ_res, mul_one]
        have hcast : (m : ZMod p) = 1 := (ZMod.castHom (dvd_refl p) (ResidueField O')).injective
          (by simpa [map_natCast, map_one] using hres_rhs.symm.trans hres_lhs)
        have hv := congrArg ZMod.val hcast
        rw [ZMod.val_natCast, ZMod.val_one, Nat.mod_eq_of_lt hm_lt] at hv; exact hv
      obtain ⟨_, htop_zpowers⟩ := zpowers_eq_top_of_prime_finrank hfin hσne
      obtain ⟨x, hx⟩ := exists_algebraMap_of_fixed_by_gen (x := β / α) htop_zpowers
        (by rw [map_div₀, show σ β = algebraMap F M ζ * β by simpa [hm1] using hσβ_eq, hσα,
          mul_div_mul_left _ _ (hζM.ne_zero hp.ne_zero)])
      refine ⟨x, fun h0 ↦ div_ne_zero hβ0 hα0 (by rw [← hx, h0, map_zero]), ?_⟩
      have hcxpF : c * x ^ p = 1 + (ζ - 1) ^ p * (d : F) := (algebraMap F M).injective <| by
        rw [map_mul, map_pow, hx, div_pow, ← hαp, mul_div_cancel₀ _ (pow_ne_zero p hα0), hβp]
      rw [hcxpF, add_sub_cancel_left, mul_div_cancel_left₀ _ (pow_ne_zero p hlne)]; exact d.2
  · intro hKum M _ _ _ _ hfin
    obtain ⟨σ, hord_σ, htop_zpowers⟩ := exists_galois_gen_of_prime_finrank (p := p) hfin
    obtain ⟨α, hα0, hσα⟩ := exists_multiplicative_hilbert90 hζ σ hord_σ
    obtain ⟨c, hc⟩ := exists_algebraMap_of_fixed_by_gen (x := α ^ p) htop_zpowers
      (by rw [map_pow, hσα, mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul])
    obtain ⟨x, hx0, hxO⟩ := hKum c (fun h0 ↦ pow_ne_zero p hα0 (by rw [← hc, h0, map_zero]))
    let d : O := ⟨(c * x ^ p - 1) / (ζ - 1) ^ p, hxO⟩; let β : M := α * algebraMap F M x
    have hβ0 : β ≠ 0 := mul_ne_zero hα0 ((_root_.map_ne_zero _).mpr hx0)
    have hσβ : σ β = algebraMap F M ζ * β := by dsimp [β]; rw [map_mul, hσα, σ.commutes]; ring
    have hβp : β ^ p = algebraMap F M (1 + (ζ - 1) ^ p * (d : F)) := by
      dsimp [β, d]; rw [mul_pow, ← hc, ← map_pow, ← map_mul,
        mul_div_cancel₀ _ (pow_ne_zero p hlne), add_sub_cancel]
    let γ : M := (β - 1) / algebraMap F M (ζ - 1)
    have hγ_root : Polynomial.eval₂ ((algebraMap F M).comp O.subtype) γ
        (kummerPoly O p lO uO d) = 0 := by
      have hmul := eval_kummerPoly_mul O lO uO d rfl hlne rfl γ
      rw [show 1 + algebraMap F M (ζ - 1) * γ = β by
        dsimp [γ]; rw [mul_div_cancel₀ _ ((_root_.map_ne_zero _).mpr hlne), add_sub_cancel],
        hβp, show algebraMap F M (1 + (ζ - 1) ^ p * (d : F)) -
          (1 + (algebraMap F M (ζ - 1)) ^ p * algebraMap F M (d : F)) = 0 by
          simp [map_add, map_one, map_mul, map_pow]] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero p ((_root_.map_ne_zero _).mpr hlne))
    let O' := O.algebraicExtension M
    have hγO' : γ ∈ O' := (mem_algebraicExtension_iff _).mpr
      ⟨kummerPoly O p lO uO d, monic_kummerPoly O hp.one_lt lO uO d, hγ_root⟩
    refine henselianDefect_eq_one_of_artinSchreier_residue O p hfin
      (residue O' ⟨γ, hγO'⟩) (residue O d) ?_ fun yb hyb ↦ ?_
    · rw [← map_kummerPoly_residue O lO uO d hlres hures, Polynomial.aeval_def,
      Polynomial.eval₂_map,
        show (algebraMap (ResidueField O) (ResidueField O')).comp (residue O) =
          (residue O').comp (algebraMap O O') from
          RingHom.ext fun a ↦ ResidueField.algebraMap_residue a,
        ← Polynomial.hom_eval₂,
        show Polynomial.eval₂ (algebraMap O O') ⟨γ, hγO'⟩ (kummerPoly O p lO uO d) = 0 from
          Subtype.ext (by change O'.subtype _ = 0; rw [Polynomial.hom_eval₂]; exact hγ_root),
        map_zero]
    · obtain ⟨y₀, rfl⟩ := residue_surjective (R := O) yb
      let f : O[X] := kummerPoly O p lO uO d
      obtain ⟨y, hy_root, _⟩ := hensel_lift_of_residue_root O f y₀
        (by rw [← Polynomial.eval_map_apply, map_kummerPoly_residue O lO uO d hlres hures,
            Polynomial.eval_artinSchreier, hyb, sub_self])
        (by rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map,
            map_kummerPoly_residue O lO uO d hlres hures, Polynomial.derivative_artinSchreier,
            Polynomial.eval_neg, Polynomial.eval_one]; exact neg_ne_zero.mpr one_ne_zero)
      let w : F := 1 + (ζ - 1) * (y : F)
      have hwp : w ^ p = 1 + (ζ - 1) ^ p * (d : F) := by
        have hmul := eval_kummerPoly_mul (M := F) O lO uO d rfl hlne rfl (y : F)
        have h0 : Polynomial.eval₂ ((algebraMap F F).comp O.subtype) (y : F) f = 0 := by
          have h1 : O.subtype (f.eval y) = 0 := by rw [hy_root.eq_zero, map_zero]
          rwa [← Polynomial.eval₂_id, Polynomial.hom_eval₂] at h1
        rw [h0, zero_mul] at hmul; simpa [w] using sub_eq_zero.mp hmul.symm
      have hw0 : w ≠ 0 :=
        fun h0 ↦ pow_ne_zero p hβ0 (by rw [hβp, ← hwp, h0, zero_pow hp.ne_zero, map_zero])
      have hζM := hζ.map_of_injective (algebraMap F M).injective
      obtain ⟨k, _, hk⟩ := hζM.eq_pow_of_pow_eq_one (ξ := β / algebraMap F M w)
        (by rw [div_pow, hβp, ← map_pow, hwp]; exact div_self (hβp ▸ pow_ne_zero p hβ0))
      have hfixβ : σ β = β := by
        rw [show β = algebraMap F M (ζ ^ k * w) by
          rw [map_mul, map_pow, hk, div_mul_cancel₀ _ ((_root_.map_ne_zero _).mpr hw0)], σ.commutes]
      rw [hσβ] at hfixβ; exact hζM.ne_one hp.one_lt (mul_right_cancel₀ hβ0 (by simpa using hfixβ))

end ArtinSchreierKummer

section CoefficientField

/-- **Equal-characteristic coefficient field lifting for Henselian valuation subrings.**
If `A ⊆ K` is a Henselian valuation subring of a perfect field `K` with the same characteristic as
its residue field `ResidueField A`, then there exists a subfield `k₀ ⊆ K` contained in `A` on which
the residue map `A →+* ResidueField A` restricts to a bijection (hence `k₀ ≃+* ResidueField A`). -/
theorem exists_coefficientField_of_henselian_equalChar {K : Type u} [Field K]
    (A : ValuationSubring K) [HenselianLocalRing A] [PerfectField K]
    (heq : ringChar K = ringChar (ResidueField A)) :
    ∃ (k₀ : Subfield K) (hk₀ : (k₀ : Set K) ⊆ A),
      Function.Bijective (fun x : k₀ ↦ residue A ⟨x.1, hk₀ x.2⟩) := by
  classical
  let S : Set (Subfield K) := {k | (k : Set K) ⊆ A}
  have hbot : (⊥ : Subfield K) ∈ S := by
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
    · have : Fact (ringChar K).Prime := ⟨hp⟩
      have : CharP K (ringChar K) := ringChar.charP K
      refine Set.Subset.trans
        (bot_le : (⊥ : Subfield K) ≤ (ZMod.castHom (dvd_refl _) K).fieldRange) ?_
      rintro _ ⟨z, rfl⟩
      rw [← ZMod.natCast_zmod_val z, map_natCast]; exact natCast_mem A z.val
    · have : CharP K 0 := h0 ▸ ringChar.charP K
      have : CharZero K := CharP.charP_to_charZero K
      have : CharP (ResidueField A) 0 := (heq.symm.trans h0) ▸ ringChar.charP (ResidueField A)
      have : CharZero (ResidueField A) := CharP.charP_to_charZero (ResidueField A)
      refine Set.Subset.trans (bot_le : (⊥ : Subfield K) ≤ (Rat.castHom K).fieldRange) ?_
      rintro _ ⟨q, rfl⟩; change (q : K) ∈ A; rw [Rat.cast_def]
      have hden_unit : IsUnit ((q.den : ℕ) : A) := notMem_maximalIdeal.mp fun h ↦
        (Nat.cast_ne_zero.mpr q.den_nz : (q.den : ResidueField A) ≠ 0)
          (by simpa using (residue_eq_zero_iff _).mpr h)
      obtain ⟨u, hu⟩ := hden_unit
      have hinv : ((q.den : K))⁻¹ ∈ A := by
        have hmul : (q.den : K) * (u⁻¹.1 : K) = 1 := by
          have := congrArg A.subtype (Units.mul_inv u); rwa [map_mul, map_one, hu] at this
        have hne : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        rw [show (q.den : K)⁻¹ = (u⁻¹.1 : K) from
          mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hmul])]; exact u⁻¹.1.2
      rw [div_eq_mul_inv]; exact A.mul_mem _ _ (intCast_mem A q.num) hinv
  obtain ⟨k₀, _, hk₀, hmax⟩ := zorn_le_nonempty₀ S (fun c hc hch y hy ↦ ⟨sSup c, fun x hx ↦ by
    obtain ⟨s, hsc, hxs⟩ := (Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).mp hx
    exact hc hsc hxs, fun z hz ↦ le_sSup hz⟩) ⊥ hbot
  let ι : k₀ →+* A :=
    { toFun := fun x ↦ ⟨x.1, hk₀ x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let φ : k₀ →+* ResidueField A := (residue A).comp ι
  refine ⟨k₀, hk₀, φ.injective, fun y ↦ ?_⟩
  obtain ⟨a, ha⟩ := residue_surjective (R := A) y
  let : Algebra k₀ (ResidueField A) := φ.toAlgebra
  have hmax_adjoin : ∀ z : K, z ∈ A → IsAlgebraic k₀ z → z ∈ k₀ := fun z hz halg ↦ by
    let L : IntermediateField k₀ K := IntermediateField.adjoin k₀ {z}
    have hL_sub : (L.toSubfield : Set K) ⊆ A := fun w hw ↦ by
      have hw' : w ∈ Algebra.adjoin k₀ ({z} : Set K) := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg]; exact hw
      let AS : Subalgebra k₀ K := { A.toSubring with
        algebraMap_mem' x := hk₀ x.2 }
      exact (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hz) : Algebra.adjoin k₀ {z} ≤ AS) hw'
    have hle : k₀ ≤ L.toSubfield := fun x hx ↦ IntermediateField.algebraMap_mem L ⟨x, hx⟩
    rw [le_antisymm hle (hmax hL_sub hle)]; exact IntermediateField.mem_adjoin_simple_self k₀ z
  by_cases halg : IsAlgebraic k₀ y
  · have hperf : PerfectField k₀ := by
      rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
      · set p := ringChar K
        have : CharP K p := ringChar.charP K
        have : ExpChar K p := ExpChar.prime hp
        have : CharP k₀ p := (RingHom.charP_iff_charP k₀.subtype p).mpr inferInstance
        have : ExpChar k₀ p := ExpChar.prime hp
        have : PerfectRing K p := PerfectField.toPerfectRing p
        have : PerfectRing k₀ p := PerfectRing.ofSurjective k₀ p fun x ↦ by
          obtain ⟨r, hr⟩ := (frobeniusEquiv K p).surjective x.1
          have hrp : r ^ p = x.1 := by simpa [frobenius_def] using hr
          have hrA : r ∈ A := by
            rw [← A.valuation_le_one_iff]; by_contra hgt; push Not at hgt
            have h1 := one_lt_pow₀ hgt hp.ne_zero
            rw [← map_pow, hrp] at h1
            exact not_lt_of_ge ((A.valuation_le_one_iff _).mpr (hk₀ x.2)) h1
          have hr_alg : IsAlgebraic k₀ r :=
            ⟨X ^ p - C x, (Polynomial.monic_X_pow_sub_C x hp.ne_zero).ne_zero, by
              simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hrp]
              exact sub_self _⟩
          refine ⟨⟨r, hmax_adjoin r hrA hr_alg⟩, Subtype.ext ?_⟩
          simpa [frobenius_def] using hrp
        exact PerfectRing.toPerfectField k₀ p
      · have : CharP K 0 := h0 ▸ ringChar.charP K
        have : CharP k₀ 0 := (RingHom.charP_iff_charP k₀.subtype 0).mpr inferInstance
        have : CharZero k₀ := CharP.charP_to_charZero k₀
        exact PerfectField.ofCharZero
    let q : k₀[X] := minpoly k₀ y
    have hq_int : IsIntegral k₀ y := halg.isIntegral
    have hq_sep : q.Separable := hperf.separable_of_irreducible (minpoly.irreducible hq_int)
    have hq_aeval : Polynomial.aeval y q = 0 := minpoly.aeval k₀ y
    have hq_deriv : Polynomial.aeval y q.derivative ≠ 0 := hq_sep.aeval_derivative_ne_zero hq_aeval
    let qA : A[X] := q.map ι
    have hres_eval : ∀ r : k₀[X], residue A ((r.map ι).eval a) = Polynomial.aeval y r := fun r ↦ by
      rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, Polynomial.eval₂_map, ha,
        Polynomial.aeval_def]; rfl
    obtain ⟨b, hb_root, hb_res⟩ := hensel_lift_of_residue_root A qA a
      (by rw [hres_eval, hq_aeval])
      (by dsimp [qA]; rw [Polynomial.derivative_map, hres_eval]; exact hq_deriv)
    have hb_alg : IsAlgebraic k₀ (b : K) := ⟨q, (minpoly.monic hq_int).ne_zero, by
      have h1 : A.subtype (qA.eval b) = 0 := by rw [hb_root.eq_zero, map_zero]
      rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, Polynomial.eval₂_map] at h1
      exact h1⟩
    exact ⟨⟨(b : K), hmax_adjoin (b : K) b.2 hb_alg⟩, by simpa [φ, ι, ha] using hb_res⟩
  · have hno : ∀ g : k₀[X], g ≠ 0 → Polynomial.aeval y g ≠ 0 := fun g hg0 h0 ↦ halg ⟨g, hg0, h0⟩
    have hunit : ∀ g : k₀[X], g ≠ 0 → IsUnit ((g.map ι).eval a) := fun g hg0 ↦
      notMem_maximalIdeal.mp fun h ↦ hno g hg0 <| by
        have h1 := (residue_eq_zero_iff _).mpr h
        rwa [← Polynomial.eval₂_id, Polynomial.hom_eval₂, Polynomial.eval₂_map, ha] at h1
    have hne0 : ∀ g : k₀[X], g ≠ 0 → g.eval₂ k₀.subtype (a : K) ≠ 0 := fun g hg0 h0 ↦ by
      have h1 : ((g.map ι).eval a : A) = 0 := Subtype.ext <| by
        change A.subtype ((g.map ι).eval a) = 0
        rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, Polynomial.eval₂_map]; exact h0
      exact not_isUnit_zero (h1 ▸ hunit g hg0)
    have hmemA : ∀ f g : k₀[X], g ≠ 0 →
        f.eval₂ k₀.subtype (a : K) / g.eval₂ k₀.subtype (a : K) ∈ A := fun f g hg0 ↦ by
      obtain ⟨u, hu⟩ := hunit g hg0
      have hg_val : (((g.map ι).eval a : A) : K) = g.eval₂ k₀.subtype (a : K) := by
        change A.subtype _ =
          _; rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, Polynomial.eval₂_map]
        rfl
      have hf_val : (((f.map ι).eval a : A) : K) = f.eval₂ k₀.subtype (a : K) := by
        change A.subtype _ =
          _; rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, Polynomial.eval₂_map]
        rfl
      have hinv : (g.eval₂ k₀.subtype (a : K))⁻¹ = (u⁻¹.1 : K) :=
        mul_left_cancel₀ (hne0 g hg0) <| by
          have h1 : (u.1 : K) * (u⁻¹.1 : K) = 1 := by
            change A.subtype u.1 * A.subtype u⁻¹.1 = 1
            rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
          rw [mul_inv_cancel₀ (hne0 g hg0), ← hg_val, ← hu, h1]
      rw [div_eq_mul_inv, hinv, ← hf_val]; exact A.mul_mem _ _ ((f.map ι).eval a).2 u⁻¹.1.2
    let k₁ : Subfield K :=
      { carrier := {z | ∃ f g : k₀[X], g ≠ 0 ∧ z = f.eval₂ k₀.subtype a / g.eval₂ k₀.subtype a}
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨f₁, g₁, hg₁, rfl⟩ ⟨f₂, g₂, hg₂, rfl⟩
          refine ⟨f₁ * g₂ + f₂ * g₁, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
            Polynomial.eval₂_mul,
            div_add_div _ _ (hne0 g₁ hg₁) (hne0 g₂ hg₂)]; ring
        neg_mem' := by
          rintro _ ⟨f, g, hg, rfl⟩; exact ⟨-f, g, hg, by rw [Polynomial.eval₂_neg, neg_div]⟩
        mul_mem' := by
          rintro _ _ ⟨f₁, g₁, hg₁, rfl⟩ ⟨f₂, g₂, hg₂, rfl⟩
          exact ⟨f₁ * f₂, g₁ * g₂, mul_ne_zero hg₁ hg₂, by
            rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul, div_mul_div_comm]⟩
        inv_mem' := by
          rintro _ ⟨f, g, hg, rfl⟩
          by_cases hf : f = 0
          · subst hf; exact ⟨0, 1, one_ne_zero, by simp⟩
          · exact ⟨g, f, hf, by rw [inv_div]⟩ }
    have hk₁_sub : (k₁ : Set K) ⊆ A := by rintro _ ⟨f, g, hg, rfl⟩; exact hmemA f g hg
    have hk₀_le : k₀ ≤ k₁ := fun x hx ↦ ⟨C ⟨x, hx⟩, 1, one_ne_zero, by simp⟩
    have ha_mem : (a : K) ∈ k₀ := by
      rw [le_antisymm hk₀_le (hmax hk₁_sub hk₀_le)]; exact ⟨X, 1, one_ne_zero, by simp⟩
    exact ⟨⟨(a : K), ha_mem⟩, ha⟩

/-- Every equal-characteristic tame valued field admits a coefficient subfield `k₀ ⊆ A` mapping
bijectively onto `ResidueField A`. -/
theorem exists_coefficientField_of_isTame_equalChar {K : Type u} [Field K]
    {A : ValuationSubring K} (hA : A.IsTame)
    (heq : ringChar K = ringChar (ResidueField A)) :
    ∃ (k₀ : Subfield K) (hk₀ : (k₀ : Set K) ⊆ A),
      Function.Bijective (fun x : k₀ ↦ residue A ⟨x.1, hk₀ x.2⟩) := by
  have : HenselianLocalRing A := hA.1
  have : PerfectField K := hA.perfectField
  exact exists_coefficientField_of_henselian_equalChar A heq

end CoefficientField

section ConcreteWitnesses

/-- The canonical valuation subring of `HahnSeries ℚ ℚ` is tame. -/
theorem isTame_hahnSeries_rat_rat :
    (HahnSeries.valuation ℚ ℚ).valuationSubring.IsTame :=
  HahnSeries.isTame_valuationSubring_rat_rat

/-- The canonical valuation subring of `HahnSeries ℚ (ZMod 2)` is tame. -/
theorem isTame_hahnSeries_rat_zmod2 :
    (HahnSeries.valuation ℚ (ZMod 2)).valuationSubring.IsTame :=
  HahnSeries.isTame_valuationSubring ℚ (ZMod 2) fun p hp _ g ↦
    ⟨g / (p : ℚ), by rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]⟩

/-- The canonical valuation subring of `HahnSeries ℚ (AlgebraicClosure (ZMod 2))` is tame. -/
theorem isTame_hahnSeries_rat_algClosure_zmod2 :
    (HahnSeries.valuation ℚ (AlgebraicClosure (ZMod 2))).valuationSubring.IsTame :=
  HahnSeries.isTame_valuationSubring ℚ (AlgebraicClosure (ZMod 2)) fun p hp _ g ↦
    ⟨g / (p : ℚ), by rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]⟩

/-- Negative sharpness witness: `HahnSeries ℤ (ZMod 2)` is not tame because its value group `ℤ`
is not `2`-divisible in residue characteristic `2`. -/
theorem not_isTame_hahnSeries_int_zmod2 :
    ¬ (HahnSeries.valuation ℤ (ZMod 2)).valuationSubring.IsTame := by
  intro hTame
  let v := HahnSeries.valuation ℤ (ZMod 2)
  let O := v.valuationSubring
  have hchar : CharP (ResidueField O) 2 :=
    (RingHom.charP_iff_charP (HahnSeries.residueFieldValuationSubringEquiv ℤ (ZMod 2)).toRingHom
      2).mpr inferInstance
  have h2div : O.IsPDivisibleValueGroup 2 := (isTame_iff.mp hTame).2.2.2 2 Nat.prime_two hchar
  let t : HahnSeries ℤ (ZMod 2) := HahnSeries.single 1 1
  have ht0 : t ≠ 0 := by simp [t]
  have hgt : O.valuation t ≠ 0 := (Valuation.ne_zero_iff _).mpr ht0
  obtain ⟨u, hu⟩ := h2div (Units.mk0 (O.valuation t) hgt)
  obtain ⟨x, hx⟩ := ValuationSubring.valuation_surjective O (u : O.ValueGroup)
  have hx0 : x ≠ 0 := (Valuation.ne_zero_iff _).mp (hx.symm ▸ u.ne_zero)
  have hval_eq : O.valuation (x ^ 2) = O.valuation t := by
    rw [map_pow, hx]; exact congrArg Units.val hu
  have hv_eq : v (x ^ 2) = v t :=
    (Valuation.isEquiv_valuation_valuationSubring v).eq_iff.mpr hval_eq
  have hvx : v (x ^ 2) = WithZero.exp (-(2 * x.order)) := by
    change HahnSeries.valuation ℤ (ZMod 2) (x ^ 2) = _
    rw [HahnSeries.valuation_eq_exp_neg_order (pow_ne_zero 2 hx0), HahnSeries.order_pow,
      nsmul_eq_mul]; simp
  have hvt : v t = WithZero.exp (-(1 : ℤ)) := HahnSeries.valuation_single 1 one_ne_zero
  rw [hvx, hvt] at hv_eq
  have hord : 2 * x.order = 1 := neg_inj.mp (WithZero.exp_injective hv_eq)
  omega

end ConcreteWitnesses

end PaperLib.ValuationSubring
