module

public import PaperLib.Dynamics.NilfactorGowers.DiscreteFourier
public import PaperLib.Dynamics.NilfactorGowers.MultiFreqSample
public import PaperLib.Dynamics.NilfactorGowers.MultiFreqSet
public import PaperLib.Dynamics.NilfactorGowers.NonnegUStat
public import PaperLib.Dynamics.NilfactorGowers.ResidueDecoupling
public import PaperLib.Dynamics.NilfactorGowers.SmoothBump
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Pi

/-!
# CRT Residue-Space Lifting and Continuous Block Extensions

This module lifts the `blockFreqs d ps S` discrete multipliers on `ℤ^d` to continuous functions on
`ℝ^d` indexed by independent finite residue coordinates `(g₀, (g_p)_{p ∈ P})`:
- `BaseRes`, `PrimeRes`, `matchesBlock`, `crtBlockEquiv`: Chinese Remainder Theorem bijection
  between residues mod `ps.blockMod S` and the product of small-prime and large-prime coordinates.
- `resContFunc`, `blockContFunc`, `blockContSpec`: continuous extensions on `ℝ^d` agreeing with
  `discMult (periodize (blockMod S) m)` and `discMult (multiFreqMult (blockFreqs d ps S) m)` at
  every `n ∈ ℤ^d`.
- `blockContFunc_smoothBump_regularity` & `blockContFunc_eq_contMult`: `smoothBump` regularity
  and exact factorization `blockContFunc ps S m f = contMult m (blockContFunc ps S ψ f)`.
- `tsum_prod_discMult_blockFreqs_eq_avg_integral`: master lattice-to-integral identity transferring
  discrete `ℤ^d` sums of `r`-fold products of `blockFreqs` multipliers to finite residue averages
  of `ℝ^d` integrals.
-/

open MeasureTheory Filter Set MeasureTheory.GaussSampling
open scoped ENNReal NNReal Topology BigOperators

namespace MeasureTheory.IonescuWainger

@[expose] public section

private lemma discMult_eq {d : ℕ} (m : (Fin d → ℝ) → ℂ) (f : (Fin d → ℤ) → ℂ)
    (n : Fin d → ℤ) :
    discMult m f n = ∫ ξ in unitCube d, m ξ * discFourier f ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) := rfl

private lemma contFourier_eq {d : ℕ} (f : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) :
    contFourier f ξ = ∫ x : Fin d → ℝ, f x *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := rfl

private lemma contFourierInv_eq {d : ℕ} (g : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    contFourierInv g x = ∫ ξ : Fin d → ℝ, g ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := rfl

private lemma contMult_eq {d : ℕ} (m : (Fin d → ℝ) → ℂ) (f : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) :
    contMult m f x = contFourierInv (fun ξ ↦ m ξ * contFourier f ξ) x := rfl

private lemma periodize_eq {d : ℕ} (Q : ℕ) (m : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) :
    periodize Q m ξ = ∑' ℓ : Fin d → ℤ, m fun i ↦ ξ i - (ℓ i : ℝ) / (Q : ℝ) := rfl

/-! ### 1. Product Residue Spaces and CRT Bijection -/

instance (ps : PrimeGrid) : NeZero ps.Q₀ := ⟨ps.hQ₀.ne'⟩

/-- Coordinate modulus at prime `p`: `ps.q p` if `p ∈ ps.P`, and `1` otherwise. -/
def primeMod (ps : PrimeGrid) (p : ℕ) : ℕ :=
  if p ∈ ps.P then ps.q p else 1

instance (ps : PrimeGrid) (p : ℕ) : NeZero (primeMod ps p) := by
  refine ⟨?_⟩
  dsimp only [primeMod]
  split_ifs with hp
  · exact (ps.q_pos hp).ne'
  · decide

/-- Small-prime residue space `G₀ = (Fin d → ZMod Q₀)`. -/
abbrev BaseRes (d : ℕ) (ps : PrimeGrid) : Type := Fin d → ZMod ps.Q₀

/-- Large-prime residue space `G_p = (Fin d → ZMod (primeMod ps p))`. -/
abbrev PrimeRes (d : ℕ) (ps : PrimeGrid) (p : ℕ) : Type := Fin d → ZMod (primeMod ps p)

/-- Canonical projection of `y : Fin d → ℤ` to `BaseRes d ps`. -/
def baseProj {d : ℕ} (ps : PrimeGrid) (y : Fin d → ℤ) : BaseRes d ps :=
  fun i ↦ (y i : ZMod ps.Q₀)

/-- Canonical projection of `y : Fin d → ℤ` to `∀ p, PrimeRes d ps p`. -/
def primeProj {d : ℕ} (ps : PrimeGrid) (y : Fin d → ℤ) : ∀ p, PrimeRes d ps p :=
  fun p i ↦ (y i : ZMod (primeMod ps p))

/-- Predicate stating that `y : Fin d → ℤ` matches residue coordinates `(g₀, g)` on `S`. -/
def matchesBlock {d : ℕ} (ps : PrimeGrid) (S : Finset ℕ)
    (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p) (y : Fin d → ℤ) : Prop :=
  (∀ i : Fin d, (y i : ZMod ps.Q₀) = g₀ i) ∧
  (∀ p ∈ S, ∀ i : Fin d, (y i : ZMod (primeMod ps p)) = g p i)

lemma nat_coprime_q_q_of_ne (ps : PrimeGrid) {p₁ p₂ : ℕ}
    (h₁ : p₁ ∈ ps.P) (h₂ : p₂ ∈ ps.P) (hne : p₁ ≠ p₂) : Nat.Coprime (ps.q p₁) (ps.q p₂) := by
  obtain ⟨e₁, _, heq₁⟩ := ps.hq_pow p₁ h₁
  obtain ⟨e₂, _, heq₂⟩ := ps.hq_pow p₂ h₂
  rw [heq₁, heq₂]
  refine Nat.Coprime.pow_left e₁ (Nat.Coprime.pow_right e₂ ?_)
  exact (ps.hprime p₁ h₁).coprime_iff_not_dvd.mpr fun hdvd ↦
    hne ((Nat.prime_dvd_prime_iff_eq (ps.hprime p₁ h₁) (ps.hprime p₂ h₂)).mp hdvd)

lemma nat_coprime_Q₀_q (ps : PrimeGrid) {p : ℕ} (hp : p ∈ ps.P) :
    Nat.Coprime ps.Q₀ (ps.q p) := by
  obtain ⟨e, _, heq⟩ := ps.hq_pow p hp
  rw [heq]
  exact Nat.Coprime.pow_right e
    ((ps.hprime p hp).coprime_iff_not_dvd.mpr (ps.hcop₀ p hp)).symm

lemma int_dvd_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (m : ι → ℕ) (z : ℤ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j))
    (hdvd : ∀ i ∈ s, (m i : ℤ) ∣ z) :
    ((∏ i ∈ s, m i : ℕ) : ℤ) ∣ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.cast_mul]
    have h1 : (m a : ℤ) ∣ z := hdvd a (Finset.mem_insert_self a s)
    have h2 : ((∏ i ∈ s, m i : ℕ) : ℤ) ∣ z :=
      ih (fun i hi j hj hij ↦
          hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
        (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    have hcop_a : Nat.Coprime (m a) (∏ i ∈ s, m i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    have hcop_int : IsCoprime (m a : ℤ) ((∏ i ∈ s, m i : ℕ) : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop_a)
    exact hcop_int.mul_dvd h1 h2

/-- **Chinese Remainder Theorem bijection** for any prime block `S ⊆ ps.P`. -/
noncomputable def crtBlockEquiv {d : ℕ} (ps : PrimeGrid) {S : Finset ℕ} (hSP : S ⊆ ps.P) :
    (Fin d → Fin (ps.blockMod S)) ≃ BaseRes d ps × ((p : S) → PrimeRes d ps p.1) := by
  let Φ : (Fin d → Fin (ps.blockMod S)) → BaseRes d ps × ((p : S) → PrimeRes d ps p.1) :=
    fun r ↦ (fun i ↦ ((r i : ℕ) : ZMod ps.Q₀), fun p i ↦ ((r i : ℕ) : ZMod (primeMod ps p.1)))
  have hinj : Function.Injective Φ := by
    intro r₁ r₂ hEq
    have h0 := congrArg Prod.fst hEq
    have hS := congrArg Prod.snd hEq
    funext i
    have hdvd₀ : (ps.Q₀ : ℤ) ∣ ((r₁ i : ℕ) : ℤ) - ((r₂ i : ℕ) : ℤ) := by
      have hi : (((r₁ i : ℕ) : ℤ) : ZMod ps.Q₀) = (((r₂ i : ℕ) : ℤ) : ZMod ps.Q₀) := by
        simpa [Φ] using congrFun h0 i
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hi.symm
    have hdvdP : ((∏ p ∈ S, ps.q p : ℕ) : ℤ) ∣ ((r₁ i : ℕ) : ℤ) - ((r₂ i : ℕ) : ℤ) := by
      refine int_dvd_prod_of_pairwise_coprime S ps.q _
        (fun p₁ hp₁ p₂ hp₂ hne ↦ nat_coprime_q_q_of_ne ps (hSP hp₁) (hSP hp₂) hne) ?_
      intro p hp
      have hpP : p ∈ ps.P := hSP hp
      have hi : (((r₁ i : ℕ) : ℤ) : ZMod (primeMod ps p)) =
          (((r₂ i : ℕ) : ℤ) : ZMod (primeMod ps p)) := by
        simpa [Φ] using congrFun (congrFun hS ⟨p, hp⟩) i
      have hmod_eq : primeMod ps p = ps.q p := by simp [primeMod, hpP]
      have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hi.symm
      rwa [hmod_eq] at hd
    have hcop_all : IsCoprime (ps.Q₀ : ℤ) ((∏ p ∈ S, ps.q p : ℕ) : ℤ) := by
      have hnc : Nat.Coprime ps.Q₀ (∏ p ∈ S, ps.q p) :=
        Nat.Coprime.prod_right fun p hp ↦ nat_coprime_Q₀_q ps (hSP hp)
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hnc)
    have hdvd_all : (ps.blockMod S : ℤ) ∣ ((r₁ i : ℕ) : ℤ) - ((r₂ i : ℕ) : ℤ) := by
      have hbm : (ps.blockMod S : ℤ) = (ps.Q₀ : ℤ) * ((∏ p ∈ S, ps.q p : ℕ) : ℤ) := by
        exact_mod_cast rfl
      rw [hbm]
      exact hcop_all.mul_dvd hdvd₀ hdvdP
    obtain ⟨c, hc⟩ := hdvd_all
    have hc0 : c = 0 := by
      by_contra hne0
      have h1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hne0
      have habs : (ps.blockMod S : ℤ) ≤ |((r₁ i : ℕ) : ℤ) - ((r₂ i : ℕ) : ℤ)| := by
        rw [hc, abs_mul, abs_of_pos (Int.natCast_pos.mpr (ps.blockMod_pos hSP))]
        nlinarith
      have hlt : |((r₁ i : ℕ) : ℤ) - ((r₂ i : ℕ) : ℤ)| < (ps.blockMod S : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      linarith
    rw [hc0, mul_zero] at hc
    exact Fin.ext (by omega)
  have hcard : Fintype.card (Fin d → Fin (ps.blockMod S)) =
      Fintype.card (BaseRes d ps × ((p : S) → PrimeRes d ps p.1)) := by
    rw [Fintype.card_pi, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp only [Fintype.card_fin, ZMod.card, Finset.prod_const, Finset.card_univ]
    have hbm : ps.blockMod S = ps.Q₀ * ∏ p ∈ S, ps.q p := rfl
    rw [hbm, mul_pow]
    congr 1
    rw [← Finset.prod_pow, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card,
      primeMod]
    simp only [hSP p.2, ↓reduceIte]
  exact Equiv.ofBijective Φ ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩)

lemma crtBlockEquiv_fst {d : ℕ} (ps : PrimeGrid) {S : Finset ℕ} (hSP : S ⊆ ps.P)
    (r : Fin d → Fin (ps.blockMod S)) (i : Fin d) :
    (crtBlockEquiv ps hSP r).1 i = ((r i : ℕ) : ZMod ps.Q₀) := rfl

lemma crtBlockEquiv_snd {d : ℕ} (ps : PrimeGrid) {S : Finset ℕ} (hSP : S ⊆ ps.P)
    (r : Fin d → Fin (ps.blockMod S)) (p : S) (i : Fin d) :
    (crtBlockEquiv ps hSP r).2 p i = ((r i : ℕ) : ZMod (primeMod ps p.1)) := rfl

lemma matchesBlock_iff_crt {d : ℕ} (ps : PrimeGrid) {S : Finset ℕ} (hSP : S ⊆ ps.P)
    (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p) (y : Fin d → ℤ) :
    matchesBlock ps S g₀ g y ↔
      ∃ a : Fin d → ℤ,
        y = fun i ↦ (ps.blockMod S : ℤ) * a i +
          (((crtBlockEquiv ps hSP).symm (g₀, fun p : S ↦ g p.1) i : ℕ) : ℤ) := by
  set r := (crtBlockEquiv ps hSP).symm (g₀, fun p : S ↦ g p.1)
  have hr_apply := (crtBlockEquiv ps hSP).apply_symm_apply (g₀, fun p : S ↦ g p.1)
  have hr₀ : ∀ i : Fin d, (((r i : ℕ) : ℤ) : ZMod ps.Q₀) = g₀ i := fun i ↦ by
    have h1 := congrFun (congrArg Prod.fst hr_apply) i
    rw [crtBlockEquiv_fst] at h1
    simpa only [Int.cast_natCast] using h1
  have hrS : ∀ p ∈ S, ∀ i : Fin d, (((r i : ℕ) : ℤ) : ZMod (primeMod ps p)) = g p i :=
    fun p hp i ↦ by
      have h1 := congrFun (congrFun (congrArg Prod.snd hr_apply) ⟨p, hp⟩) i
      rw [crtBlockEquiv_snd] at h1
      simpa only [Int.cast_natCast] using h1
  constructor
  · rintro ⟨h0, hS⟩
    have hdvd_all : ∀ i : Fin d, (ps.blockMod S : ℤ) ∣ (y i - ((r i : ℕ) : ℤ)) := fun i ↦ by
      have hd0 : (ps.Q₀ : ℤ) ∣ (y i - ((r i : ℕ) : ℤ)) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ((hr₀ i).trans (h0 i).symm)
      have hdP : ((∏ p ∈ S, ps.q p : ℕ) : ℤ) ∣ (y i - ((r i : ℕ) : ℤ)) := by
        refine int_dvd_prod_of_pairwise_coprime S ps.q _
          (fun p₁ hp₁ p₂ hp₂ hne ↦ nat_coprime_q_q_of_ne ps (hSP hp₁) (hSP hp₂) hne) ?_
        intro p hp
        have hmod_eq : primeMod ps p = ps.q p := by simp [primeMod, hSP hp]
        have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
          ((hrS p hp i).trans (hS p hp i).symm)
        rwa [hmod_eq] at hd
      have hcop_all : IsCoprime (ps.Q₀ : ℤ) ((∏ p ∈ S, ps.q p : ℕ) : ℤ) := by
        have hnc : Nat.Coprime ps.Q₀ (∏ p ∈ S, ps.q p) :=
          Nat.Coprime.prod_right fun p hp ↦ nat_coprime_Q₀_q ps (hSP hp)
        exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hnc)
      have hbm : (ps.blockMod S : ℤ) = (ps.Q₀ : ℤ) * ((∏ p ∈ S, ps.q p : ℕ) : ℤ) := by
        exact_mod_cast rfl
      rw [hbm]
      exact hcop_all.mul_dvd hd0 hdP
    choose a ha using hdvd_all
    exact ⟨a, funext fun i ↦ by linarith [ha i]⟩
  · rintro ⟨a, rfl⟩
    refine ⟨fun i ↦ ?_, fun p hp i ↦ ?_⟩
    · have hd0 : (ps.Q₀ : ℤ) ∣ (ps.blockMod S : ℤ) * a i :=
        dvd_mul_of_dvd_left (by exact_mod_cast dvd_mul_right ps.Q₀ _) _
      have hEq : (((ps.blockMod S : ℤ) * a i : ℤ) : ZMod ps.Q₀) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd0
      rw [Int.cast_add, hEq, zero_add]
      exact hr₀ i
    · have hmod_eq : primeMod ps p = ps.q p := by simp [primeMod, hSP hp]
      have hdP : (primeMod ps p : ℤ) ∣ (ps.blockMod S : ℤ) * a i := by
        rw [hmod_eq]
        have h1 : ps.q p ∣ ps.blockMod S :=
          (Finset.dvd_prod_of_mem _ hp).trans (dvd_mul_left _ _)
        exact dvd_mul_of_dvd_left (by exact_mod_cast h1) _
      have hEq : (((ps.blockMod S : ℤ) * a i : ℤ) : ZMod (primeMod ps p)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdP
      rw [Int.cast_add, hEq, zero_add]
      exact hrS p hp i

/-! ### 2. Continuous Block Extensions `resContFunc` and `blockContFunc` -/

/-- Continuous extension of `periodize (ps.blockMod S) m` on residue class `(g₀, g)`. -/
noncomputable def resContFunc {d : ℕ} (ps : PrimeGrid) (S : Finset ℕ)
    (m : (Fin d → ℝ) → ℂ) (f : (Fin d → ℤ) → ℂ)
    (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p) (x : Fin d → ℝ) : ℂ :=
  ((ps.blockMod S : ℂ) ^ d) *
    contFourierInv (fun ξ ↦ m ξ *
      discFourier (fun y ↦ by classical exact if matchesBlock ps S g₀ g y then f y else 0) ξ) x

/-- Continuous extension of `blockFreqs d ps S` via Möbius inclusion–exclusion. -/
noncomputable def blockContFunc {d : ℕ} (ps : PrimeGrid) (S : Finset ℕ)
    (m : (Fin d → ℝ) → ℂ) (f : (Fin d → ℤ) → ℂ)
    (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p) (x : Fin d → ℝ) : ℂ :=
  ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) *
    resContFunc ps S' m f g₀ g x

@[simp]
lemma resContFunc_zero {d : ℕ} (ps : PrimeGrid) (S : Finset ℕ)
    (m : (Fin d → ℝ) → ℂ) (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p) (x : Fin d → ℝ) :
    resContFunc ps S m 0 g₀ g x = 0 := by
  simp only [resContFunc, contFourierInv_eq, Pi.zero_apply, ite_self]
  rw [show (fun _ : Fin d → ℤ ↦ (0 : ℂ)) = 0 from rfl]
  simp

lemma resContFunc_dep {d : ℕ} (ps : PrimeGrid) (S : Finset ℕ)
    (m : (Fin d → ℝ) → ℂ) (f : (Fin d → ℤ) → ℂ)
    (g₀ : BaseRes d ps) {g₁ g₂ : ∀ p, PrimeRes d ps p}
    (hEq : ∀ p ∈ S, g₁ p = g₂ p) (x : Fin d → ℝ) :
    resContFunc ps S m f g₀ g₁ x = resContFunc ps S m f g₀ g₂ x := by
  classical
  have hm : ∀ y, matchesBlock ps S g₀ g₁ y ↔ matchesBlock ps S g₀ g₂ y := fun y ↦ by
    simp only [matchesBlock]
    exact and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ by rw [hEq p hp]
  dsimp only [resContFunc]
  rw [contFourierInv_eq, contFourierInv_eq]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hfun : (fun y ↦ if matchesBlock ps S g₀ g₁ y then f y else 0) =
      (fun y ↦ if matchesBlock ps S g₀ g₂ y then f y else 0) := by
    funext y; simp only [hm y]
  rw [hfun]

lemma blockContFunc_dep {d : ℕ} (ps : PrimeGrid) (S : Finset ℕ)
    (m : (Fin d → ℝ) → ℂ) (f : (Fin d → ℤ) → ℂ)
    (g₀ : BaseRes d ps) {g₁ g₂ : ∀ p, PrimeRes d ps p}
    (hEq : ∀ p ∈ S, g₁ p = g₂ p) (x : Fin d → ℝ) :
    blockContFunc ps S m f g₀ g₁ x = blockContFunc ps S m f g₀ g₂ x := by
  refine Finset.sum_congr rfl fun S' hS' ↦ ?_
  rw [resContFunc_dep ps S' m f g₀ fun p hp ↦ hEq p (Finset.mem_powerset.mp hS' hp)]

/-- The Fourier spectrum function whose inverse Fourier transform equals `blockContFunc`. -/
noncomputable def blockContSpec {d : ℕ} (ps : PrimeGrid) (S : Finset ℕ)
    (m : (Fin d → ℝ) → ℂ) (f : (Fin d → ℤ) → ℂ)
    (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p) (ξ : Fin d → ℝ) : ℂ :=
  m ξ * ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) * ((ps.blockMod S' : ℂ) ^ d) *
    discFourier (fun y ↦ by classical exact if matchesBlock ps S' g₀ g y then f y else 0) ξ

private lemma support_ite_matches_subset {d : ℕ} (ps : PrimeGrid) (S' : Finset ℕ)
    (f : (Fin d → ℤ) → ℂ) (hf : (Function.support f).Finite)
    (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p) :
    Function.support (fun y ↦ by classical exact if matchesBlock ps S' g₀ g y then f y else 0) ⊆
      (hf.toFinset : Set (Fin d → ℤ)) := by
  classical
  intro y hy
  rw [Function.mem_support] at hy
  simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
  intro h0
  exact hy (by simp [h0])

lemma blockContFunc_eq_contFourierInv {d : ℕ} (ps : PrimeGrid) (S : Finset ℕ)
    {m : (Fin d → ℝ) → ℂ} {R B : ℝ} (_hR : 0 < R)
    (hm_meas : AEStronglyMeasurable m volume) (hm_bdd : ∀ ξ, ‖m ξ‖ ≤ B)
    (hm_supp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → m ξ = 0)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p) (x : Fin d → ℝ) :
    blockContFunc ps S m f g₀ g x = contFourierInv (blockContSpec ps S m f g₀ g) x := by
  classical
  have hint_S' : ∀ S' ∈ S.powerset, Integrable (fun ξ : Fin d → ℝ ↦
      ((-1 : ℂ) ^ (S.card - S'.card)) * ((ps.blockMod S' : ℂ) ^ d) *
        (m ξ * discFourier (fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0) ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))) volume := by
    intro S' _
    have hsub := support_ite_matches_subset ps S' f hf g₀ g
    have hf_sub : (Function.support fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0).Finite :=
      (hf.toFinset.finite_toSet).subset hsub
    have hcont_df : Continuous (discFourier fun y ↦
        if matchesBlock ps S' g₀ g y then f y else 0) :=
      continuous_discFourier_of_finite_support hf_sub
    have hbdd_df : ∀ ξ, ‖discFourier (fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0) ξ‖ ≤
        ∑ y ∈ hf.toFinset, ‖f y‖ := fun ξ ↦ by
      rw [discFourier_eq_sum hsub]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
      rw [norm_mul]
      have hn : ‖Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))‖ =
          1 := by
        simpa [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul] using
          norm_exp_phase_sample (-2 * Real.pi) (fun i ↦ (y i : ℝ)) ξ
      rw [hn, mul_one]; split_ifs <;> simp
    have hdom : Integrable (Set.indicator (symmCube d R) fun _ : Fin d → ℝ ↦
        ((ps.blockMod S' : ℝ) ^ d) * (max B 0 * ∑ y ∈ hf.toFinset, ‖f y‖)) volume :=
      (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
        (integrableOn_const (volume_symmCube_ne_top d R))
    refine hdom.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · have hexp : Continuous fun ξ : Fin d → ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by
        fun_prop
      exact aestronglyMeasurable_const.mul
        ((hm_meas.mul hcont_df.aestronglyMeasurable).mul hexp.aestronglyMeasurable)
    · by_cases hξ : ξ ∈ symmCube d R
      · rw [Set.indicator_of_mem hξ, norm_mul, norm_mul, norm_mul, norm_mul,
          norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, Complex.norm_natCast]
        have hn : ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ =
            1 := by
          simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
            norm_exp_phase_sample (2 * Real.pi) x ξ
        rw [hn, mul_one]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ((hm_bdd ξ).trans (le_max_left _ _))
          (hbdd_df ξ) (norm_nonneg _) (le_max_right _ _)) (by positivity)
      · have hex : ∃ i, R ≤ |ξ i| := by
          by_contra hall; push Not at hall; exact hξ fun i _ ↦ abs_le.mp (hall i).le
        rw [Set.indicator_of_notMem hξ, hm_supp ξ hex]; simp
  unfold blockContFunc resContFunc
  simp only [contFourierInv_eq]
  have h1 : ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) * (((ps.blockMod S' : ℂ) ^ d) *
        ∫ ξ : Fin d → ℝ, m ξ *
          discFourier (fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0) ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
      ∑ S' ∈ S.powerset, ∫ ξ : Fin d → ℝ,
        ((-1 : ℂ) ^ (S.card - S'.card)) * ((ps.blockMod S' : ℂ) ^ d) *
          (m ξ * discFourier (fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0) ξ *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) := by
    refine Finset.sum_congr rfl fun S' _ ↦ ?_
    rw [← mul_assoc, ← integral_const_mul]
  rw [h1, ← integral_finsetSum _ hint_S']
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [blockContSpec]
  set E : ℂ := Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
  calc ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) * ((ps.blockMod S' : ℂ) ^ d) *
          (m ξ * discFourier (fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0) ξ * E)
      = ∑ S' ∈ S.powerset, (m ξ * (((-1 : ℂ) ^ (S.card - S'.card)) * ((ps.blockMod S' : ℂ) ^ d) *
          discFourier (fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0) ξ)) * E :=
        Finset.sum_congr rfl fun S' _ ↦ by ring
    _ = (m ξ * ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) * ((ps.blockMod S' : ℂ) ^ d) *
          discFourier (fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0) ξ) * E := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]

lemma blockContSpec_meas_bdd_supp {d : ℕ} (ps : PrimeGrid) (S : Finset ℕ)
    {m : (Fin d → ℝ) → ℂ} {R B : ℝ}
    (hm_meas : AEStronglyMeasurable m volume) (hm_bdd : ∀ ξ, ‖m ξ‖ ≤ B)
    (hm_supp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → m ξ = 0)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p) :
    AEStronglyMeasurable (blockContSpec ps S m f g₀ g) volume ∧
    (∃ C : ℝ, ∀ ξ, ‖blockContSpec ps S m f g₀ g ξ‖ ≤ C) ∧
    (∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → blockContSpec ps S m f g₀ g ξ = 0) := by
  classical
  have hcont_term : ∀ S' ∈ S.powerset, Continuous (fun ξ : Fin d → ℝ ↦
      ((-1 : ℂ) ^ (S.card - S'.card)) * ((ps.blockMod S' : ℂ) ^ d) *
        discFourier (fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0) ξ) := fun S' _ ↦ by
    have hdfc := continuous_discFourier_of_finite_support
      ((hf.toFinset.finite_toSet).subset (support_ite_matches_subset ps S' f hf g₀ g))
    exact continuous_const.mul hdfc
  have hsum_cont : Continuous (fun ξ : Fin d → ℝ ↦
      ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) * ((ps.blockMod S' : ℂ) ^ d) *
        discFourier (fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0) ξ) := by
    have := hcont_term; fun_prop
  refine ⟨hm_meas.mul hsum_cont.aestronglyMeasurable, ?_, fun ξ hξ ↦ by
    simp [blockContSpec, hm_supp ξ hξ]⟩
  refine ⟨max B 0 * ∑ S' ∈ S.powerset, ((ps.blockMod S' : ℝ) ^ d) * ∑ y ∈ hf.toFinset, ‖f y‖,
    fun ξ ↦ ?_⟩
  dsimp only [blockContSpec]
  rw [norm_mul]
  refine mul_le_mul ((hm_bdd ξ).trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S' _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [discFourier_eq_sum (support_ite_matches_subset ps S' f hf g₀ g)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  rw [norm_mul]
  have hn : ‖Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))‖ = 1 := by
    simpa [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul] using
      norm_exp_phase_sample (-2 * Real.pi) (fun i ↦ (y i : ℝ)) ξ
  rw [hn, mul_one]; split_ifs <;> simp

/-- **Exact agreement of `resContFunc` with `discMult (periodize (blockMod S) m)` on `ℤ^d`**. -/
public theorem resContFunc_eq_discMult_periodize {d : ℕ} (ps : PrimeGrid)
    {S : Finset ℕ} (hSP : S ⊆ ps.P) {m : (Fin d → ℝ) → ℂ}
    (hm : AEStronglyMeasurable m volume) (hmb : ∃ B : ℝ, ∀ ξ, ‖m ξ‖ ≤ B)
    (hsupp : ∀ ξ, (∃ i : Fin d, 1 / (2 * (ps.blockMod S : ℝ)) ≤ |ξ i|) → m ξ = 0)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite) (n : Fin d → ℤ) :
    resContFunc ps S m f (baseProj ps n) (primeProj ps n) (fun i ↦ (n i : ℝ)) =
      discMult (periodize (ps.blockMod S) m) f n := by
  classical
  set Q : ℕ := ps.blockMod S
  have hQ : 0 < Q := ps.blockMod_pos hSP
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  set r : Fin d → Fin Q := (crtBlockEquiv ps hSP).symm
    (baseProj ps n, fun p : S ↦ primeProj ps n p.1)
  have hmatch_n : matchesBlock ps S (baseProj ps n) (primeProj ps n) n :=
    ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  obtain ⟨b, hb⟩ := (matchesBlock_iff_crt ps hSP (baseProj ps n) (primeProj ps n) n).mp hmatch_n
  have hrhs_dm : discMult (periodize (ps.blockMod S) m) f n =
      ∫ ζ : Fin d → ℝ, m (fun i ↦ ζ i / (Q : ℝ)) *
        discFourier (fun a : Fin d → ℤ ↦ f (fun i ↦ (Q : ℤ) * a i + ((r i : ℕ) : ℤ))) ζ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ) * (ζ i : ℂ)) := by
    rw [hb]; exact discMult_periodize_residue_open hQ hm hmb hsupp hf r b
  rw [hrhs_dm]
  let F : (Fin d → ℝ) → ℂ := fun ζ ↦
    m (fun i ↦ ζ i / (Q : ℝ)) *
      discFourier (fun a : Fin d → ℤ ↦ f (fun i ↦ (Q : ℤ) * a i + ((r i : ℕ) : ℤ))) ζ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ) * (ζ i : ℂ))
  have hchg := integral_scale_shift_pi (Q : ℝ) hQpos.ne' (0 : Fin d → ℝ) F
  have hscale : ((Q : ℝ) ^ d) • (∫ ξ : Fin d → ℝ, F (fun i ↦ (Q : ℝ) * ξ i)) =
      ∫ ζ : Fin d → ℝ, F ζ := by
    have h0 := congrArg (fun z : ℂ ↦ ((Q : ℝ) ^ d) • z) hchg
    simp only [Pi.zero_apply, add_zero, abs_of_pos hQpos, smul_smul, ← mul_pow,
      mul_inv_cancel₀ hQpos.ne', one_pow, one_smul] at h0
    exact h0
  rw [← hscale, Complex.real_smul]
  have hcastQ : (((Q : ℝ) ^ d : ℝ) : ℂ) = (Q : ℂ) ^ d := by push_cast; rfl
  rw [hcastQ]
  unfold resContFunc
  rw [contFourierInv_eq]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [F]
  have harg : (fun i : Fin d ↦ (Q : ℝ) * ξ i / (Q : ℝ)) = ξ := by
    funext i; field_simp [hQpos.ne']
  rw [harg]
  let φ : (Fin d → ℤ) → (Fin d → ℤ) := fun a i ↦ (Q : ℤ) * a i + ((r i : ℕ) : ℤ)
  have hφ_inj : Function.Injective φ := fun a₁ a₂ hEq ↦ funext fun i ↦ by
    have hi := congrFun hEq i
    have hQne : (Q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hQ.ne'
    exact mul_left_cancel₀ hQne (by linarith)
  have hdf_eq :
      discFourier (fun y ↦ if matchesBlock ps S (baseProj ps n) (primeProj ps n) y then f y else 0)
        ξ =
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (((r i : ℕ) : ℤ) : ℂ) * (ξ i : ℂ)) *
        discFourier (fun a : Fin d → ℤ ↦ f (φ a)) (fun i ↦ (Q : ℝ) * ξ i) := by
    have hfin_a : (Function.support fun a : Fin d → ℤ ↦ f (φ a)).Finite :=
      hf.preimage hφ_inj.injOn
    let sA : Finset (Fin d → ℤ) := hfin_a.toFinset
    let sY : Finset (Fin d → ℤ) := sA.image φ
    have hsubY : Function.support
        (fun y ↦ if matchesBlock ps S (baseProj ps n) (primeProj ps n) y then f y else 0) ⊆
        (sY : Set (Fin d → ℤ)) := by
      intro y hy
      rw [Function.mem_support] at hy
      split_ifs at hy with hm_y
      · obtain ⟨a, rfl⟩ := (matchesBlock_iff_crt ps hSP _ _ y).mp hm_y
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, hfin_a.mem_toFinset.mpr hy, rfl⟩)
      · exact absurd rfl hy
    have hsubA : Function.support (fun a : Fin d → ℤ ↦ f (φ a)) ⊆ (sA : Set (Fin d → ℤ)) :=
      fun a ha ↦ Finset.mem_coe.mpr (hfin_a.mem_toFinset.mpr ha)
    rw [discFourier_eq_sum hsubY, discFourier_eq_sum hsubA,
      Finset.sum_image (fun a₁ _ a₂ _ h ↦ hφ_inj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hma : matchesBlock ps S (baseProj ps n) (primeProj ps n) (φ a) :=
      (matchesBlock_iff_crt ps hSP _ _ (φ a)).mpr ⟨a, rfl⟩
    simp only [hma, ↓reduceIte]
    have hexp :
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, ((φ a i : ℤ) : ℂ) * (ξ i : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (((r i : ℕ) : ℤ) : ℂ) * (ξ i : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin d, (a i : ℂ) * (((Q : ℝ) * ξ i : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [φ, Int.cast_add, Int.cast_mul, Int.cast_natCast, Complex.ofReal_mul,
        Complex.ofReal_natCast, add_mul, Finset.sum_add_distrib, mul_add]
      ring_nf
    rw [hexp]; ring
  rw [hdf_eq]
  have hnb : ∀ i : Fin d, ((n i : ℤ) : ℝ) = ((Q : ℤ) * b i + ((r i : ℕ) : ℤ) : ℤ) := fun i ↦ by
    have := congrFun hb i; exact_mod_cast this
  simp_rw [hnb]
  have hexp_b :
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (((r i : ℕ) : ℤ) : ℂ) * (ξ i : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, ((((Q : ℤ) * b i + ((r i : ℕ) : ℤ) : ℤ) : ℝ) : ℂ) * (ξ i : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (b i : ℂ) * (((Q : ℝ) * ξ i : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_intCast, add_mul,
      Finset.sum_add_distrib, mul_add]
    ring_nf
  calc m ξ * (Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin d, (((r i : ℕ) : ℤ) : ℂ) * (ξ i : ℂ)) *
        discFourier (fun a ↦ f (φ a)) (fun i ↦ (Q : ℝ) * ξ i)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((((Q : ℤ) * b i + ((r i : ℕ) : ℤ) : ℤ) : ℝ) : ℂ) * (ξ i : ℂ))
      = m ξ * discFourier (fun a ↦ f (φ a)) (fun i ↦ (Q : ℝ) * ξ i) *
          (Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, (((r i : ℕ) : ℤ) : ℂ) * (ξ i : ℂ)) *
           Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((((Q : ℤ) * b i + ((r i : ℕ) : ℤ) : ℤ) : ℝ) : ℂ) * (ξ i : ℂ))) := by
          ring
    _ = _ := by rw [hexp_b]

/-- **Exact agreement of `blockContFunc` with `discMult (multiFreqMult (blockFreqs d ps S) m)`**. -/
public theorem blockContFunc_eq_discMult_blockFreqs {d : ℕ} (ps : PrimeGrid)
    {S : Finset ℕ} (hSP : S ⊆ ps.P) {m : (Fin d → ℝ) → ℂ}
    (hm : AEStronglyMeasurable m volume) (hmb : ∃ B : ℝ, ∀ ξ, ‖m ξ‖ ≤ B)
    (hsupp : ∀ ξ, (∃ i : Fin d, 1 / (2 * (ps.blockMod S : ℝ)) ≤ |ξ i|) → m ξ = 0)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite) (n : Fin d → ℤ) :
    blockContFunc ps S m f (baseProj ps n) (primeProj ps n) (fun i ↦ (n i : ℝ)) =
      discMult (multiFreqMult (blockFreqs d ps S) m) f n := by
  have hQ1 : (1 : ℝ) ≤ (ps.blockMod S : ℝ) := by exact_mod_cast ps.blockMod_pos hSP
  have hsupp_half : ∀ ξ : Fin d → ℝ, (∃ i : Fin d, (1 / 2 : ℝ) ≤ |ξ i|) → m ξ = 0 :=
    fun ξ ⟨i, hi⟩ ↦ hsupp ξ ⟨i, by
      have : 1 / (2 * (ps.blockMod S : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact this.trans hi⟩
  have hsupp_sub : ∀ S' ∈ S.powerset,
      ∀ ξ : Fin d → ℝ, (∃ i : Fin d, 1 / (2 * (ps.blockMod S' : ℝ)) ≤ |ξ i|) → m ξ = 0 := by
    intro S' hS' ξ ⟨i, hi⟩
    have hS'S : S' ⊆ S := Finset.mem_powerset.mp hS'
    have hle : (ps.blockMod S' : ℝ) ≤ (ps.blockMod S : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (ps.blockMod_pos hSP) (ps.blockMod_dvd_of_subset hS'S)
    have hS'pos : (0 : ℝ) < (ps.blockMod S' : ℝ) :=
      Nat.cast_pos.mpr (ps.blockMod_pos (hS'S.trans hSP))
    have hdiv : 1 / (2 * (ps.blockMod S : ℝ)) ≤ 1 / (2 * (ps.blockMod S' : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    exact hsupp ξ ⟨i, hdiv.trans hi⟩
  have hm_eq : multiFreqMult (blockFreqs d ps S) m =
      fun ξ ↦ ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) *
        periodize (ps.blockMod S') m ξ :=
    funext fun ξ ↦ multiFreqMult_blockFreqs ps hSP hsupp_half ξ
  rw [hm_eq, discMult_eq]
  have hint_per : ∀ S' ∈ S.powerset, Integrable (fun ξ : Fin d → ℝ ↦
      ((-1 : ℂ) ^ (S.card - S'.card)) * periodize (ps.blockMod S') m ξ * discFourier f ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)))
      (volume.restrict (unitCube d)) := by
    intro S' hS'
    have hS'P : S' ⊆ ps.P := (Finset.mem_powerset.mp hS').trans hSP
    have hQ' : 0 < ps.blockMod S' := ps.blockMod_pos hS'P
    obtain ⟨B, hB⟩ := hmb
    have hcont_df : Continuous (discFourier f) := continuous_discFourier_of_finite_support hf
    have hbdd_df : ∀ ξ, ‖discFourier f ξ‖ ≤ ∑ y ∈ hf.toFinset, ‖f y‖ := fun ξ ↦ by
      rw [discFourier_eq_sum (fun y hy ↦ Finset.mem_coe.mpr (hf.mem_toFinset.mpr hy))]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
      rw [norm_mul]
      have hn : ‖Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))‖ =
          1 := by
        simpa [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul] using
          norm_exp_phase_sample (-2 * Real.pi) (fun i ↦ (y i : ℝ)) ξ
      rw [hn, mul_one]
    let Cdf : ℝ := ∑ y ∈ hf.toFinset, ‖f y‖
    let box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦
      Finset.Icc (-(2 * (ps.blockMod S' : ℤ) + 2)) (2 * (ps.blockMod S' : ℤ) + 2)
    have hper_fin : ∀ ξ ∈ unitCube d, periodize (ps.blockMod S') m ξ =
        ∑ ℓ ∈ box, m (fun i ↦ ξ i - (ℓ i : ℝ) / (ps.blockMod S' : ℝ)) := fun ξ hξ ↦ by
      rw [periodize_eq]
      refine tsum_eq_sum fun ℓ hℓ ↦ ?_
      by_contra hne
      refine hℓ (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_)
      have hlt : |ξ i - (ℓ i : ℝ) / (ps.blockMod S' : ℝ)| < 1 / 2 := by
        by_contra hge; push Not at hge; exact hne (hsupp_half _ ⟨i, hge⟩)
      have hQ'pos : (0 : ℝ) < (ps.blockMod S' : ℝ) := Nat.cast_pos.mpr hQ'
      have h01 := Set.mem_Ico.mp (hξ i (Set.mem_univ i))
      rw [abs_lt] at hlt
      have h1 : -(1 / 2 : ℝ) * (ps.blockMod S' : ℝ) < (ℓ i : ℝ) := by
        have := (mul_lt_mul_iff_left₀ hQ'pos).mpr
          (by linarith : -(1 / 2 : ℝ) < (ℓ i : ℝ) / (ps.blockMod S' : ℝ))
        rwa [div_mul_cancel₀ _ hQ'pos.ne'] at this
      have h2 : (ℓ i : ℝ) < (3 / 2 : ℝ) * (ps.blockMod S' : ℝ) := by
        have := (mul_lt_mul_iff_left₀ hQ'pos).mpr
          (by linarith : (ℓ i : ℝ) / (ps.blockMod S' : ℝ) < 3 / 2)
        rwa [div_mul_cancel₀ _ hQ'pos.ne'] at this
      constructor
      · have hcast : ((-(2 * (ps.blockMod S' : ℤ) + 2) : ℤ) : ℝ) < (ℓ i : ℝ) := by
          push_cast; linarith
        exact_mod_cast hcast.le
      · have hcast : (ℓ i : ℝ) < ((2 * (ps.blockMod S' : ℤ) + 2 : ℤ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hcast.le
    have hper_meas : AEStronglyMeasurable (periodize (ps.blockMod S') m)
        (volume.restrict (unitCube d)) := by
      refine AEStronglyMeasurable.congr ?_
        ((ae_restrict_iff' (measurableSet_unitCube d)).mpr (ae_of_all _ fun ξ hξ ↦
          (hper_fin ξ hξ).symm))
      refine Finset.aestronglyMeasurable_fun_sum box fun ℓ _ ↦ ?_
      have hmp : MeasurePreserving
          (fun ξ : Fin d → ℝ ↦ fun i ↦ ξ i - (ℓ i : ℝ) / (ps.blockMod S' : ℝ)) volume volume :=
        measurePreserving_sub_right volume (fun i ↦ (ℓ i : ℝ) / (ps.blockMod S' : ℝ))
      exact (hm.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).restrict
    refine Integrable.mono' (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
      (C := (box.card : ℝ) * max B 0 * max Cdf 0)) ?_ ?_
    · have hexp : Continuous fun ξ : Fin d → ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) := by
        fun_prop
      exact ((aestronglyMeasurable_const.mul hper_meas).mul
        hcont_df.aestronglyMeasurable.restrict).mul hexp.aestronglyMeasurable.restrict
    · refine (ae_restrict_iff' (measurableSet_unitCube d)).mpr (ae_of_all _ fun ξ hξ ↦ ?_)
      rw [hper_fin ξ hξ, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul]
      have hn : ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))‖ =
          1 := by
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
          norm_exp_phase_sample (2 * Real.pi) (fun i ↦ (n i : ℝ)) ξ
      rw [hn, mul_one]
      have hsum_b : ‖∑ ℓ ∈ box, m (fun i ↦ ξ i - (ℓ i : ℝ) / (ps.blockMod S' : ℝ))‖ ≤
          (box.card : ℝ) * max B 0 :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦ (hB _).trans (le_max_left _ _)).trans
          (by rw [Finset.sum_const, nsmul_eq_mul]))
      exact mul_le_mul hsum_b ((hbdd_df ξ).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  have hrew : (fun ξ : Fin d → ℝ ↦
      (∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) * periodize (ps.blockMod S') m ξ) *
        discFourier f ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))) =
      fun ξ ↦ ∑ S' ∈ S.powerset,
        ((-1 : ℂ) ^ (S.card - S'.card)) * periodize (ps.blockMod S') m ξ * discFourier f ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) := by
    funext ξ; rw [Finset.sum_mul, Finset.sum_mul]
  rw [hrew, integral_finsetSum _ hint_per]
  unfold blockContFunc
  refine Finset.sum_congr rfl fun S' hS' ↦ ?_
  have hS'P : S' ⊆ ps.P := (Finset.mem_powerset.mp hS').trans hSP
  rw [resContFunc_eq_discMult_periodize ps hS'P hm hmb (hsupp_sub S' hS') hf n, discMult_eq,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)

/-! ### 3. Smooth-Bump Regularity and Continuous Multiplier Factorization -/

private noncomputable def liftSmoothKernel (d : ℕ) (r : ℝ) (y : Fin d → ℝ) : ℂ :=
  ∏ i : Fin d, ((4 * r : ℝ) : ℂ) * smoothKernel1D (4 * r * y i)

private lemma integrable_liftSmoothKernel (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (liftSmoothKernel d r) volume := by
  unfold liftSmoothKernel; rw [volume_pi]
  exact MeasureTheory.Integrable.fintype_prod fun _ ↦
    (integrable_smoothKernel1D.comp_mul_left' (by positivity : (4 * r : ℝ) ≠ 0)).const_mul _

private lemma contFourier_liftSmoothKernel (d : ℕ) {r : ℝ} (hr : 0 < r) (ξ : Fin d → ℝ) :
    contFourier (liftSmoothKernel d r) ξ = smoothBump d r ξ := by
  change ∫ x : Fin d → ℝ, (∏ i : Fin d, ((4 * r : ℝ) : ℂ) * smoothKernel1D (4 * r * x i)) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
    ∏ i : Fin d, smoothBump1D (ξ i / (4 * r))
  have hprod : (fun x : Fin d → ℝ ↦
      (∏ i : Fin d, ((4 * r : ℝ) : ℂ) * smoothKernel1D (4 * r * x i)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
      fun x ↦ ∏ i : Fin d, (((4 * r : ℝ) : ℂ) * smoothKernel1D (4 * r * x i)) *
        Complex.exp (-2 * Real.pi * Complex.I * (x i : ℂ) * (ξ i : ℂ)) := by
    ext x; rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 2; ring
  rw [hprod, MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun (i : Fin d) (t : ℝ) ↦
    ((4 * r : ℝ) : ℂ) * smoothKernel1D (4 * r * t) *
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ i : ℂ)))]
  exact Finset.prod_congr rfl fun i _ ↦ fourier_scaled_smoothKernel1D (by positivity) (ξ i)

private lemma contFourierInv_smoothBump_eq_kernel (d : ℕ) {r : ℝ} (hr : 0 < r) (x : Fin d → ℝ) :
    contFourierInv (smoothBump d r) x = liftSmoothKernel d r x := by
  let F := liftSmoothKernel d r
  have hFc : Continuous F := by
    have hc := continuous_smoothKernel1D
    unfold F liftSmoothKernel; fun_prop
  have hFi : Integrable F volume := integrable_liftSmoothKernel d hr
  have hFhat : Integrable (contFourier F) volume := by
    have heq : contFourier F = smoothBump d r := funext (contFourier_liftSmoothKernel d hr)
    rw [heq]
    have hdom : Integrable (Set.indicator (symmCube d (2 * r)) fun _ : Fin d → ℝ ↦ (1 : ℝ))
        volume :=
      (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
        (integrableOn_const (volume_symmCube_ne_top d (2 * r)))
    refine hdom.mono' (continuous_smoothBump d r).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ symmCube d (2 * r)
    · rw [Set.indicator_of_mem hξ]; exact norm_smoothBump_le_one d r ξ
    · have hex : ∃ i, 2 * r ≤ |ξ i| := by
        by_contra hall; push Not at hall; exact hξ fun i _ ↦ abs_le.mp (hall i).le
      rw [Set.indicator_of_notMem hξ, smoothBump_eq_zero hr hex, norm_zero]
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let FE : EuclideanSpace ℝ (Fin d) → ℂ := F ∘ e
  have hFEc : Continuous FE := hFc.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))
  have hFEi : Integrable FE volume := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hFi
  have hinner : ∀ u v : EuclideanSpace ℝ (Fin d), inner ℝ u v = ∑ i : Fin d, e u i * e v i :=
    fun u v ↦ by rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [e, mul_comm]
  have hhat_eq : ∀ w : EuclideanSpace ℝ (Fin d),
      FourierTransform.fourier FE w = contFourier F (e w) := fun w ↦ by
    change FourierTransform.fourier FE w = ∫ y : Fin d → ℝ,
      F y * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (e w i : ℂ))
    rw [Real.fourier_eq', ← hmp.integral_comp' (g := fun y ↦ F y *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (e w i : ℂ)))]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [FE, Function.comp_apply, smul_eq_mul, hinner]
    rw [mul_comm]; congr 2; push_cast; ring
  have hFEhat : Integrable (FourierTransform.fourier FE) volume := by
    rw [show FourierTransform.fourier FE = contFourier F ∘ e from funext hhat_eq]
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hFhat
  have hinv := congrArg (fun g ↦ g (e.symm x)) (hFEc.fourierInv_fourier_eq hFEi hFEhat)
  have hinv_eq : FourierTransform.fourierInv (FourierTransform.fourier FE) (e.symm x) =
      contFourierInv (contFourier F) x := by
    change FourierTransform.fourierInv (FourierTransform.fourier FE) (e.symm x) = ∫ ξ : Fin d → ℝ,
      contFourier F ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
    rw [Real.fourierInv_eq', ← hmp.integral_comp' (g := fun ξ ↦ contFourier F ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [hhat_eq, smul_eq_mul, hinner, MeasurableEquiv.apply_symm_apply]
    rw [mul_comm]; congr 2; push_cast
    simp_rw [mul_comm (x _ : ℂ)]; ring
  have hcf : contFourier F = smoothBump d r := funext (contFourier_liftSmoothKernel d hr)
  rw [← hcf, ← hinv_eq, hinv]
  simp [FE, F]

/-- **Regularity and Fourier identity for `blockContFunc` with `smoothBump d R`**:
the smooth-cutoff extension `F := blockContFunc ps S (smoothBump d R) f g₀ g` is continuous and
integrable on `ℝ^d`, and its continuous Fourier transform equals `blockContSpec` everywhere. -/
public theorem blockContFunc_smoothBump_regularity {d : ℕ} (ps : PrimeGrid) (S : Finset ℕ)
    {R : ℝ} (hR : 0 < R) {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p) :
    Continuous (blockContFunc ps S (smoothBump d R) f g₀ g) ∧
    Integrable (blockContFunc ps S (smoothBump d R) f g₀ g) volume ∧
    Integrable (contFourier (blockContFunc ps S (smoothBump d R) f g₀ g)) volume ∧
    (∀ ξ : Fin d → ℝ, contFourier (blockContFunc ps S (smoothBump d R) f g₀ g) ξ =
      blockContSpec ps S (smoothBump d R) f g₀ g ξ) := by
  classical
  let coeff (S' : Finset ℕ) (y : Fin d → ℤ) : ℂ :=
    ((-1 : ℂ) ^ (S.card - S'.card)) * ((ps.blockMod S' : ℂ) ^ d) *
      (if matchesBlock ps S' g₀ g y then f y else 0)
  have hexpr : ∀ x : Fin d → ℝ,
      blockContFunc ps S (smoothBump d R) f g₀ g x =
        ∑ S' ∈ S.powerset, ∑ y ∈ hf.toFinset,
          coeff S' y * liftSmoothKernel d R (fun i ↦ x i - (y i : ℝ)) := by
    intro x
    unfold blockContFunc resContFunc
    simp only [contFourierInv_eq]
    refine Finset.sum_congr rfl fun S' _ ↦ ?_
    have hdf : ∀ ξ : Fin d → ℝ,
        discFourier (fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0) ξ =
          ∑ y ∈ hf.toFinset, (if matchesBlock ps S' g₀ g y then f y else 0) *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) :=
      fun ξ ↦ discFourier_eq_sum (support_ite_matches_subset ps S' f hf g₀ g) ξ
    have hint_y : ∀ y ∈ hf.toFinset, Integrable (fun ξ : Fin d → ℝ ↦
        smoothBump d R ξ * ((if matchesBlock ps S' g₀ g y then f y else 0) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) volume := by
      intro y _
      have hdom : Integrable (Set.indicator (symmCube d (2 * R)) fun _ : Fin d → ℝ ↦ ‖f y‖)
          volume :=
        (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
          (integrableOn_const (volume_symmCube_ne_top d (2 * R)))
      refine hdom.mono' (by have := continuous_smoothBump d R; fun_prop) (ae_of_all _ fun ξ ↦ ?_)
      by_cases hξ : ξ ∈ symmCube d (2 * R)
      · rw [Set.indicator_of_mem hξ, norm_mul, norm_mul, norm_mul]
        have hn1 : ‖Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))‖ =
            1 := by
          simpa [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul] using
            norm_exp_phase_sample (-2 * Real.pi) (fun i ↦ (y i : ℝ)) ξ
        have hn2 : ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ =
            1 := by
          simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
            norm_exp_phase_sample (2 * Real.pi) x ξ
        rw [hn1, hn2, mul_one, mul_one]
        have hif : ‖if matchesBlock ps S' g₀ g y then f y else 0‖ ≤ ‖f y‖ := by
          split_ifs <;> simp
        calc ‖smoothBump d R ξ‖ * ‖if matchesBlock ps S' g₀ g y then f y else 0‖
            ≤ 1 * ‖f y‖ := mul_le_mul (norm_smoothBump_le_one d R ξ) hif (norm_nonneg _) zero_le_one
          _ = ‖f y‖ := one_mul _
      · have hex : ∃ i, 2 * R ≤ |ξ i| := by
          by_contra hall; push Not at hall; exact hξ fun i _ ↦ abs_le.mp (hall i).le
        rw [Set.indicator_of_notMem hξ, smoothBump_eq_zero hR hex]; simp
    have hint_eq : (∫ ξ : Fin d → ℝ, smoothBump d R ξ *
          discFourier (fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0) ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
        ∑ y ∈ hf.toFinset, ∫ ξ : Fin d → ℝ,
          smoothBump d R ξ * ((if matchesBlock ps S' g₀ g y then f y else 0) *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by
      rw [← integral_finsetSum _ hint_y]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [hdf ξ]
      let g : (Fin d → ℤ) → ℂ := fun y ↦ (if matchesBlock ps S' g₀ g y then f y else 0) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))
      let E : ℂ := Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
      change smoothBump d R ξ * (∑ y ∈ hf.toFinset, g y) * E =
        ∑ y ∈ hf.toFinset, smoothBump d R ξ * g y * E
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hint_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hterm : (∫ ξ : Fin d → ℝ,
        smoothBump d R ξ * ((if matchesBlock ps S' g₀ g y then f y else 0) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
        (if matchesBlock ps S' g₀ g y then f y else 0) *
          liftSmoothKernel d R (fun i ↦ x i - (y i : ℝ)) := by
      rw [← contFourierInv_smoothBump_eq_kernel d hR, contFourierInv_eq, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      have hexp :
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (((x i - (y i : ℝ) : ℝ) : ℂ)) * (ξ i : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [Complex.ofReal_sub, Complex.ofReal_intCast, sub_mul, Finset.sum_sub_distrib]
        ring
      calc smoothBump d R ξ * ((if matchesBlock ps S' g₀ g y then f y else 0) *
              Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
          = (if matchesBlock ps S' g₀ g y then f y else 0) * (smoothBump d R ξ *
              (Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) *
               Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))) := by
              ring
        _ = _ := by rw [hexp]
    rw [hterm]
    dsimp only [coeff]; ring
  have hfun_eq : blockContFunc ps S (smoothBump d R) f g₀ g =
      fun x ↦ ∑ S' ∈ S.powerset, ∑ y ∈ hf.toFinset,
        coeff S' y * liftSmoothKernel d R (fun i ↦ x i - (y i : ℝ)) := funext hexpr
  have hKcont : Continuous (liftSmoothKernel d R) := by
    have := continuous_smoothKernel1D; unfold liftSmoothKernel; fun_prop
  have hKint : Integrable (liftSmoothKernel d R) volume := integrable_liftSmoothKernel d hR
  have hcont : Continuous (blockContFunc ps S (smoothBump d R) f g₀ g) := by
    rw [hfun_eq]; fun_prop
  have hint : Integrable (blockContFunc ps S (smoothBump d R) f g₀ g) volume := by
    rw [hfun_eq]
    refine integrable_finsetSum _ fun S' _ ↦ integrable_finsetSum _ fun y _ ↦ ?_
    exact (hKint.comp_sub_right (fun i ↦ (y i : ℝ))).const_mul (coeff S' y)
  have hhat : ∀ ξ : Fin d → ℝ,
      contFourier (blockContFunc ps S (smoothBump d R) f g₀ g) ξ =
        blockContSpec ps S (smoothBump d R) f g₀ g ξ := by
    intro ξ
    rw [hfun_eq, contFourier_eq]
    have hrew : (fun x : Fin d → ℝ ↦
        (∑ S' ∈ S.powerset, ∑ y ∈ hf.toFinset,
          coeff S' y * liftSmoothKernel d R (fun i ↦ x i - (y i : ℝ))) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
        fun x ↦ ∑ S' ∈ S.powerset, ∑ y ∈ hf.toFinset,
          coeff S' y * (liftSmoothKernel d R (fun i ↦ x i - (y i : ℝ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) := by
      funext x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S' _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    have hint_term : ∀ S' ∈ S.powerset, ∀ y ∈ hf.toFinset, Integrable (fun x : Fin d → ℝ ↦
        coeff S' y * (liftSmoothKernel d R (fun i ↦ x i - (y i : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))) volume := by
      intro S' _ y _
      refine ((hKint.comp_sub_right (fun i ↦ (y i : ℝ))).norm.const_mul ‖coeff S' y‖).mono'
        (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul (coeff S' y), norm_mul (liftSmoothKernel d R _)]
      have hn : ‖Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ =
          1 := by
        simpa [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul] using
          norm_exp_phase_sample (-2 * Real.pi) x ξ
      rw [hn, mul_one]; exact le_rfl
    rw [hrew, integral_finsetSum _ fun S' hS' ↦
      integrable_finsetSum _ fun y hy ↦ hint_term S' hS' y hy]
    have hshift_eval : ∀ S' ∈ S.powerset, ∀ y ∈ hf.toFinset,
        (∫ x : Fin d → ℝ, coeff S' y * (liftSmoothKernel d R (fun i ↦ x i - (y i : ℝ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))) =
          coeff S' y * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) *
            smoothBump d R ξ := by
      intro S' _ y _
      rw [integral_const_mul, ← integral_add_right_eq_self _ (fun i ↦ (y i : ℝ))]
      have harg : (fun x : Fin d → ℝ ↦
          liftSmoothKernel d R (fun i ↦ (x + fun j ↦ (y j : ℝ)) i - (y i : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, (((x + fun j ↦ (y j : ℝ)) i : ℝ) : ℂ) * (ξ i : ℂ))) =
          fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) *
            (liftSmoothKernel d R x *
              Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) := by
        funext x
        have hsub : (fun i : Fin d ↦ (x + fun j ↦ (y j : ℝ)) i - (y i : ℝ)) = x := by
          funext i; simp
        rw [hsub]
        have hexp : Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : Fin d, (((x + fun j ↦ (y j : ℝ)) i : ℝ) : ℂ) * (ξ i : ℂ)) =
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          simp only [Pi.add_apply, Complex.ofReal_add, Complex.ofReal_intCast, add_mul,
            Finset.sum_add_distrib]
          ring
        rw [hexp]; ring
      rw [harg, integral_const_mul]
      change coeff S' y *
          (Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) *
            contFourier (liftSmoothKernel d R) ξ) = _
      rw [contFourier_liftSmoothKernel d hR ξ]; ring
    dsimp only [blockContSpec]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' hS' ↦ ?_
    rw [integral_finsetSum _ fun y hy ↦ hint_term S' hS' y hy,
      Finset.sum_congr rfl fun y hy ↦ hshift_eval S' hS' y hy]
    rw [discFourier_eq_sum (support_ite_matches_subset ps S' f hf g₀ g),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [coeff]; ring
  have hhat_int : Integrable (contFourier (blockContFunc ps S (smoothBump d R) f g₀ g)) volume := by
    rw [show contFourier (blockContFunc ps S (smoothBump d R) f g₀ g) =
      blockContSpec ps S (smoothBump d R) f g₀ g from funext hhat]
    obtain ⟨hm, ⟨C, hC⟩, hsupp⟩ := blockContSpec_meas_bdd_supp ps S
      (continuous_smoothBump d R).aestronglyMeasurable (norm_smoothBump_le_one d R)
      (fun ξ hξ ↦ smoothBump_eq_zero hR hξ) hf g₀ g
    have hdom : Integrable (Set.indicator (symmCube d (2 * R)) fun _ : Fin d → ℝ ↦ max C 0)
        volume :=
      (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
        (integrableOn_const (volume_symmCube_ne_top d (2 * R)))
    refine hdom.mono' hm (ae_of_all _ fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ symmCube d (2 * R)
    · rw [Set.indicator_of_mem hξ]; exact (hC ξ).trans (le_max_left _ _)
    · have hex : ∃ i, 2 * R ≤ |ξ i| := by
        by_contra hall; push Not at hall; exact hξ fun i _ ↦ abs_le.mp (hall i).le
      rw [Set.indicator_of_notMem hξ, hsupp ξ hex, norm_zero]
  exact ⟨hcont, hint, hhat_int, hhat⟩

/-- **Continuous multiplier factorization** for `blockContFunc`:
if `m` is supported in `symmCube d R`, then
`blockContFunc ps S m f g₀ g = contMult m (blockContFunc ps S (smoothBump d R) f g₀ g)`. -/
public theorem blockContFunc_eq_contMult {d : ℕ} (ps : PrimeGrid) (S : Finset ℕ)
    {m : (Fin d → ℝ) → ℂ} {R Bm : ℝ} (hR : 0 < R)
    (hm_meas : AEStronglyMeasurable m volume) (hm_bdd : ∀ ξ, ‖m ξ‖ ≤ Bm)
    (hm_supp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → m ξ = 0)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p) :
    ∀ x : Fin d → ℝ,
      blockContFunc ps S m f g₀ g x =
        contMult m (blockContFunc ps S (smoothBump d R) f g₀ g) x := by
  intro x
  have hhat := (blockContFunc_smoothBump_regularity ps S hR hf g₀ g).2.2.2
  rw [blockContFunc_eq_contFourierInv ps S hR hm_meas hm_bdd hm_supp hf g₀ g x, contMult_eq]
  congr 1
  funext ξ
  rw [hhat ξ]
  dsimp only [blockContSpec]
  by_cases hξ : ∀ i : Fin d, |ξ i| ≤ R
  · rw [smoothBump_eq_one hR fun i _ ↦ abs_le.mp (hξ i), one_mul]
  · push Not at hξ
    obtain ⟨i, hi⟩ := hξ
    rw [hm_supp ξ ⟨i, hi.le⟩, zero_mul, zero_mul]

/-! ### 4. Master Lattice-to-Integral Transfer for `blockFreqs` Multipliers -/

/-- **Master lattice-to-integral transfer** for products of `blockFreqs` multipliers on `ℤ^d`. -/
public theorem tsum_prod_discMult_blockFreqs_eq_avg_integral {d r : ℕ} (hr : 1 ≤ r)
    (ps : PrimeGrid) {S : Fin r → Finset ℕ} (hSP : ∀ j, S j ⊆ ps.P)
    {R B : ℝ} (hR : 0 < R)
    (hRU : (r : ℝ) * R ≤ 1 / (2 * (ps.blockMod (Finset.univ.biUnion S) : ℝ)))
    {m : Fin r → (Fin d → ℝ) → ℂ}
    (hm_meas : ∀ j, AEStronglyMeasurable (m j) volume)
    (hm_bdd : ∀ j ξ, ‖m j ξ‖ ≤ B)
    (hm_supp : ∀ j ξ, (∃ i : Fin d, R ≤ |ξ i|) → m j ξ = 0)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (base : ∀ p, PrimeRes d ps p) :
    (∀ g₀ g, Integrable (fun x : Fin d → ℝ ↦
        ∏ j : Fin r, ‖blockContFunc ps (S j) (m j) f g₀ g x‖ ^ 2) volume) ∧
    HasSum (fun n : Fin d → ℤ ↦
        ∏ j : Fin r, ‖discMult (multiFreqMult (blockFreqs d ps (S j)) (m j)) f n‖ ^ 2)
      (finAvg fun g₀ : BaseRes d ps ↦
        finAvgOn ps.P base fun g ↦
          ∫ x : Fin d → ℝ, ∏ j : Fin r, ‖blockContFunc ps (S j) (m j) f g₀ g x‖ ^ 2) := by
  classical
  set U : Finset ℕ := Finset.univ.biUnion S
  have hUP : U ⊆ ps.P := Finset.biUnion_subset.mpr fun j _ ↦ hSP j
  set Q : ℕ := ps.blockMod U
  have hQ : 0 < Q := ps.blockMod_pos hUP
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hS_sub_U : ∀ j : Fin r, S j ⊆ U := fun j ↦ Finset.subset_biUnion_of_mem S (Finset.mem_univ j)
  have hspec_all : ∀ (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p),
      Integrable (fun x : Fin d → ℝ ↦
        ∏ j : Fin r, ‖blockContFunc ps (S j) (m j) f g₀ g x‖ ^ 2) volume ∧
      ∀ c : Fin d → ℝ,
        HasSum (fun b : Fin d → ℤ ↦
            ∏ j : Fin r, ‖blockContFunc ps (S j) (m j) f g₀ g
              (fun i ↦ (Q : ℝ) * (b i : ℝ) + c i)‖ ^ 2)
          ((Q : ℝ)⁻¹ ^ d * ∫ x : Fin d → ℝ,
            ∏ j : Fin r, ‖blockContFunc ps (S j) (m j) f g₀ g x‖ ^ 2) := by
    intro g₀ g
    have hprops := fun j : Fin r ↦
      blockContSpec_meas_bdd_supp ps (S j) (hm_meas j) (hm_bdd j) (hm_supp j) hf g₀ g
    choose Cj hCj using fun j ↦ (hprops j).2.1
    set Bmax : ℝ := ∑ j : Fin r, max (Cj j) 0
    have hBmax : ∀ j ξ, ‖blockContSpec ps (S j) (m j) f g₀ g ξ‖ ≤ Bmax := fun j ξ ↦
      ((hCj j ξ).trans (le_max_left _ _)).trans
        (Finset.single_le_sum (fun k _ ↦ le_max_right (Cj k) 0) (Finset.mem_univ j))
    have hfun_eq : ∀ j x, blockContFunc ps (S j) (m j) f g₀ g x =
        contFourierInv (blockContSpec ps (S j) (m j) f g₀ g) x := fun j x ↦
      blockContFunc_eq_contFourierInv ps (S j) hR (hm_meas j) (hm_bdd j) (hm_supp j) hf g₀ g x
    have h0 := hasSum_prod_sq_contFourierInv_lattice hr hQ hR hRU
      (fun j ↦ (hprops j).1) hBmax (fun j ↦ (hprops j).2.2) 0
    refine ⟨by simpa only [← hfun_eq] using h0.1, fun c ↦ ?_⟩
    have hc := hasSum_prod_sq_contFourierInv_lattice hr hQ hR hRU
      (fun j ↦ (hprops j).1) hBmax (fun j ↦ (hprops j).2.2) c
    simpa only [← hfun_eq] using hc.2
  refine ⟨fun g₀ g ↦ (hspec_all g₀ g).1, ?_⟩
  let eDiv : (Fin d → ℤ) ≃ (Fin d → Fin Q) × (Fin d → ℤ) :=
    { toFun := fun n ↦ (fun i ↦ ⟨(n i % (Q : ℤ)).toNat, by
          have hmod_nn : 0 ≤ n i % (Q : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hQ.ne')
          have hmod_lt : n i % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hQ)
          omega⟩,
        fun i ↦ n i / (Q : ℤ))
      invFun := fun ⟨res, b⟩ i ↦ (Q : ℤ) * b i + ((res i : ℕ) : ℤ)
      left_inv := fun n ↦ funext fun i ↦ by
        have hmod_nn : 0 ≤ n i % (Q : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hQ.ne')
        dsimp only
        rw [Int.toNat_of_nonneg hmod_nn]
        exact Int.mul_ediv_add_emod (n i) (Q : ℤ)
      right_inv := fun ⟨res, b⟩ ↦ Prod.ext (funext fun i ↦ Fin.ext <| by
        have hmod : ((Q : ℤ) * b i + ((res i : ℕ) : ℤ)) % (Q : ℤ) = ((res i : ℕ) : ℤ) := by
          rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg _)
            (Int.ofNat_lt.mpr (res i).2)]
        dsimp only; rw [hmod]; exact Int.toNat_natCast (res i).1) (funext fun i ↦ by
        dsimp only
        rw [Int.mul_add_ediv_left _ _ (Int.natCast_ne_zero.mpr hQ.ne'),
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Int.ofNat_lt.mpr (res i).2), add_zero]) }
  let liftG (res : Fin d → Fin Q) : ∀ p, PrimeRes d ps p := fun p ↦
    if h : p ∈ U then (crtBlockEquiv ps hUP res).2 ⟨p, h⟩ else base p
  have hsupp_j : ∀ j : Fin r,
      ∀ ξ : Fin d → ℝ, (∃ i : Fin d, 1 / (2 * (ps.blockMod (S j) : ℝ)) ≤ |ξ i|) → m j ξ = 0 := by
    intro j ξ ⟨i, hi⟩
    have hdvd : ps.blockMod (S j) ∣ Q := ps.blockMod_dvd_of_subset (hS_sub_U j)
    have hle : (ps.blockMod (S j) : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hQ hdvd
    have hpos_j : (0 : ℝ) < (ps.blockMod (S j) : ℝ) :=
      Nat.cast_pos.mpr (ps.blockMod_pos (hSP j))
    have hRle : R ≤ 1 / (2 * (Q : ℝ)) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      calc R = 1 * R := (one_mul R).symm
        _ ≤ (r : ℝ) * R := mul_le_mul_of_nonneg_right hr1 hR.le
        _ ≤ 1 / (2 * (Q : ℝ)) := hRU
    have hdiv : 1 / (2 * (Q : ℝ)) ≤ 1 / (2 * (ps.blockMod (S j) : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    exact hm_supp j ξ ⟨i, (hRle.trans hdiv).trans hi⟩
  have hres_sum : ∀ res : Fin d → Fin Q,
      HasSum (fun b : Fin d → ℤ ↦
          ∏ j : Fin r, ‖discMult (multiFreqMult (blockFreqs d ps (S j)) (m j)) f
            (eDiv.symm (res, b))‖ ^ 2)
        ((Q : ℝ)⁻¹ ^ d * ∫ x : Fin d → ℝ,
          ∏ j : Fin r, ‖blockContFunc ps (S j) (m j) f
            (crtBlockEquiv ps hUP res).1 (liftG res) x‖ ^ 2) := by
    intro res
    have hmatch_b : ∀ b : Fin d → ℤ,
        baseProj ps (eDiv.symm (res, b)) = (crtBlockEquiv ps hUP res).1 ∧
        ∀ p ∈ U, primeProj ps (eDiv.symm (res, b)) p = liftG res p := by
      intro b
      have hm := (matchesBlock_iff_crt ps hUP (crtBlockEquiv ps hUP res).1 (liftG res)
        (eDiv.symm (res, b))).mpr ⟨b, funext fun i ↦ by
          have hsymm : (crtBlockEquiv ps hUP).symm
              ((crtBlockEquiv ps hUP res).1, fun p : U ↦ liftG res p.1) = res := by
            have heq : ((crtBlockEquiv ps hUP res).1, fun p : U ↦ liftG res p.1) =
                crtBlockEquiv ps hUP res := by
              refine Prod.ext rfl (funext fun p ↦ ?_); simp [liftG, p.2]
            rw [heq, Equiv.symm_apply_apply]
          simp [eDiv, hsymm, Q]⟩
      exact ⟨funext fun i ↦ hm.1 i, fun p hp ↦ funext fun i ↦ hm.2 p hp i⟩
    have hterm_eq : ∀ b : Fin d → ℤ,
        (∏ j : Fin r, ‖discMult (multiFreqMult (blockFreqs d ps (S j)) (m j)) f
            (eDiv.symm (res, b))‖ ^ 2) =
        ∏ j : Fin r, ‖blockContFunc ps (S j) (m j) f (crtBlockEquiv ps hUP res).1 (liftG res)
            (fun i ↦ (Q : ℝ) * (b i : ℝ) + ((res i : ℕ) : ℝ))‖ ^ 2 := fun b ↦ by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← blockContFunc_eq_discMult_blockFreqs ps (hSP j) (hm_meas j) ⟨B, hm_bdd j⟩
        (hsupp_j j) hf (eDiv.symm (res, b)), (hmatch_b b).1]
      have hdep := blockContFunc_dep ps (S j) (m j) f (crtBlockEquiv ps hUP res).1
        (fun p hp ↦ (hmatch_b b).2 p (hS_sub_U j hp))
        (fun i ↦ ((eDiv.symm (res, b) i : ℤ) : ℝ))
      rw [hdep]
      have harg : (fun i : Fin d ↦ ((eDiv.symm (res, b) i : ℤ) : ℝ)) =
          fun i ↦ (Q : ℝ) * (b i : ℝ) + ((res i : ℕ) : ℝ) := by
        funext i; simp [eDiv]
      rw [harg]
    simp_rw [hterm_eq]
    exact (hspec_all (crtBlockEquiv ps hUP res).1 (liftG res)).2 (fun i ↦ ((res i : ℕ) : ℝ))
  have hhasSum_prod : HasSum (fun p : (Fin d → Fin Q) × (Fin d → ℤ) ↦
      ∏ j : Fin r, ‖discMult (multiFreqMult (blockFreqs d ps (S j)) (m j)) f
        (eDiv.symm p)‖ ^ 2)
      (∑ res : Fin d → Fin Q, (Q : ℝ)⁻¹ ^ d * ∫ x : Fin d → ℝ,
        ∏ j : Fin r, ‖blockContFunc ps (S j) (m j) f
          (crtBlockEquiv ps hUP res).1 (liftG res) x‖ ^ 2) := by
    let F : (Fin d → Fin Q) × (Fin d → ℤ) → ℝ := fun p ↦
      ∏ j : Fin r, ‖discMult (multiFreqMult (blockFreqs d ps (S j)) (m j)) f (eDiv.symm p)‖ ^ 2
    have hfib : ∀ res : Fin d → Fin Q,
        HasSum (fun p : (Fin d → Fin Q) × (Fin d → ℤ) ↦ if p.1 = res then F p else 0)
          ((Q : ℝ)⁻¹ ^ d * ∫ x : Fin d → ℝ,
            ∏ j : Fin r, ‖blockContFunc ps (S j) (m j) f
              (crtBlockEquiv ps hUP res).1 (liftG res) x‖ ^ 2) := fun res ↦ by
      have hinj : Function.Injective (fun b : Fin d → ℤ ↦ (res, b)) :=
        fun _ _ h ↦ (Prod.mk.inj h).2
      refine (hinj.hasSum_iff (f := fun p : (Fin d → Fin Q) × (Fin d → ℤ) ↦
          if p.1 = res then F p else 0) fun p hp ↦ ?_).mp ?_
      · have hne : p.1 ≠ res := fun hEq ↦ hp ⟨p.2, Prod.ext hEq.symm rfl⟩
        simp [hne]
      · exact (hres_sum res).congr_fun fun b ↦ by simp [F]
    have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin d → Fin Q))) fun res _ ↦ hfib res
    refine hsum.congr_fun fun p ↦ ?_
    simp [F]
  have hhasSum_n : HasSum (fun n : Fin d → ℤ ↦
      ∏ j : Fin r, ‖discMult (multiFreqMult (blockFreqs d ps (S j)) (m j)) f n‖ ^ 2)
      (∑ res : Fin d → Fin Q, (Q : ℝ)⁻¹ ^ d * ∫ x : Fin d → ℝ,
        ∏ j : Fin r, ‖blockContFunc ps (S j) (m j) f
          (crtBlockEquiv ps hUP res).1 (liftG res) x‖ ^ 2) :=
    (eDiv.symm.hasSum_iff (f := fun n ↦
      ∏ j : Fin r, ‖discMult (multiFreqMult (blockFreqs d ps (S j)) (m j)) f n‖ ^ 2)).mp
      hhasSum_prod
  have hrhs_eq :
      (∑ res : Fin d → Fin Q, (Q : ℝ)⁻¹ ^ d * ∫ x : Fin d → ℝ,
          ∏ j : Fin r, ‖blockContFunc ps (S j) (m j) f
            (crtBlockEquiv ps hUP res).1 (liftG res) x‖ ^ 2) =
      finAvg (fun g₀ : BaseRes d ps ↦
        finAvgOn ps.P base fun g ↦
          ∫ x : Fin d → ℝ, ∏ j : Fin r, ‖blockContFunc ps (S j) (m j) f g₀ g x‖ ^ 2) := by
    have hP_to_U : ∀ g₀ : BaseRes d ps,
        finAvgOn ps.P base (fun g ↦
            ∫ x : Fin d → ℝ, ∏ j : Fin r, ‖blockContFunc ps (S j) (m j) f g₀ g x‖ ^ 2) =
        finAvgOn U base (fun g ↦
            ∫ x : Fin d → ℝ, ∏ j : Fin r, ‖blockContFunc ps (S j) (m j) f g₀ g x‖ ^ 2) := by
      intro g₀
      have hdisj : Disjoint U (ps.P \ U) := Finset.disjoint_sdiff
      have hunion : U ∪ (ps.P \ U) = ps.P := Finset.union_sdiff_of_subset hUP
      rw [← hunion, finAvgOn_union hdisj]
      refine congrArg (finAvgOn U base) (funext fun g ↦ ?_)
      refine finAvgOn_of_disjoint_dep hdisj.symm g (S := U) fun g₁ g₂ hEq ↦ ?_
      refine integral_congr_ae (ae_of_all _ fun x ↦ Finset.prod_congr rfl fun j _ ↦ ?_)
      rw [blockContFunc_dep ps (S j) (m j) f g₀ fun p hp ↦ hEq p (hS_sub_U j hp)]
    simp_rw [hP_to_U]
    have hcard_Q : (Fintype.card (BaseRes d ps) : ℝ) *
        (Fintype.card ((p : U) → PrimeRes d ps p.1) : ℝ) = (Q : ℝ) ^ d := by
      have hnat : Fintype.card (BaseRes d ps) * Fintype.card ((p : U) → PrimeRes d ps p.1) =
          Q ^ d := by
        rw [← Fintype.card_prod, ← Fintype.card_congr (crtBlockEquiv ps hUP)]
        simp [Fintype.card_pi, Fintype.card_fin, Q]
      exact_mod_cast hnat
    rw [← Finset.mul_sum]
    rw [show (∑ res : Fin d → Fin Q, ∫ x : Fin d → ℝ,
        ∏ j : Fin r, ‖blockContFunc ps (S j) (m j) f
          (crtBlockEquiv ps hUP res).1 (liftG res) x‖ ^ 2) =
        ∑ p : BaseRes d ps × ((p : U) → PrimeRes d ps p.1), ∫ x : Fin d → ℝ,
          ∏ j : Fin r, ‖blockContFunc ps (S j) (m j) f p.1
            (fun q ↦ if h : q ∈ U then p.2 ⟨q, h⟩ else base q) x‖ ^ 2 from by
      rw [← (crtBlockEquiv ps hUP).sum_comp]]
    rw [Fintype.sum_prod_type]
    simp only [finAvg_def, finAvgOn_def, ← Finset.mul_sum, ← mul_assoc, ← mul_inv, hcard_Q,
      inv_pow]
  rwa [hrhs_eq] at hhasSum_n

end

end MeasureTheory.IonescuWainger
