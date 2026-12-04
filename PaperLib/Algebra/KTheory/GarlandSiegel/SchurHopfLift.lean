/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex

/-!
# Schur–Hopf Universal Central-Extension Bar Homology Lift

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the inhomogeneous degree-two bar cocycle transgression and commutator-word bar-cycle lifting theorem
on `PureSteinberg N R` and `elemSubgroup N R` (`3 ≤ N`):

1. **Commutator Word Decomposition of Unstable Steinberg Groups (`3 ≤ N`)**:
   `commProd`, `commProd_nil`, `commProd_cons`, `commProd_append`, `exists_commProd_inv`,
   `steinbergGen_eq_commutator`, and `exists_commProd_steinberg`.
2. **Normalized Elementary Section, Deviation Functional, and Transgressed `2`-Cocycle**:
   `elemProj`, `val_elemProj_apply`, `elemProj_surjective`, `mem_pureTameKer_iff_elemProj`,
   `elemSec`, `elemSec_one`, `elemProj_elemSec`, `mul_inv_elemSec_mem_ker`, `tameDev`,
   `tameDev_elemSec`, `tameDev_one`, `tameDev_of_mem_ker`, `elemCocycle`, `elemCocycle_apply`,
   `elemCocycle_one_left`, `elemCocycle_one_right`, `tameDev_mul`, `tameDev_inv`,
   `tameDev_commutator`, `elemCocycle_two_cocycle`, `cocycleChainHom`, `cocycleChainHom_single`,
   `cocycleChainHom_comp_face`, `cocycleBarHom`, and `cocycleBarHom_mk`.
3. **Telescoping Commutator Bar `2`-Chains and the Schur–Hopf Lift **:
   `commStepChain`, `commStepChain_ones`, `barEdgeBdry_commStepChain`,
   `cocycleChainHom_commStepChain`, `commListChain`, `commListChain_nil`, `commListChain_cons`,
   `barEdgeBdry_commListChain`, `cocycleChainHom_commListChain`, `mem_range_cocycleBarHom`, and
   `exists_barHom_extension`.
-/

public noncomputable section

open scoped commutatorElement
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex

namespace PaperLib.Algebra.KTheory.GarlandSiegel.SchurHopfLift

/-! ### 1. Commutator Word Decomposition of Unstable Steinberg Groups (`3 ≤ N`) -/

/-- Right-associated product `⁅a₁, b₁⁆ * ⋯ * ⁅aᵣ, bᵣ⁆` of commutators attached to a list of pairs
in a group `G` (`\label{def:gs-shl-commprod}`). -/
@[expose]
def commProd {G : Type*} [Group G] : List (G × G) → G
  | [] => 1
  | p :: L => ⁅p.1, p.2⁆ * commProd L

/-- Empty commutator product evaluates to `1` (`\label{def:gs-shl-commprod}`). -/
@[simp]
theorem commProd_nil {G : Type*} [Group G] : commProd ([] : List (G × G)) = 1 :=
  rfl

/-- Cons recurrence for `commProd` (`\label{def:gs-shl-commprod}`). -/
@[simp]
theorem commProd_cons {G : Type*} [Group G] (p : G × G) (L : List (G × G)) :
    commProd (p :: L) = ⁅p.1, p.2⁆ * commProd L :=
  rfl

/-- Multiplicativity of `commProd` under list concatenation (`\label{thm:gs-shl-perfect}`). -/
theorem commProd_append {G : Type*} [Group G] (L₁ L₂ : List (G × G)) :
    commProd (L₁ ++ L₂) = commProd L₁ * commProd L₂ := by
  induction L₁ with
  | nil => simp
  | cons p L ih => simp [ih, mul_assoc]

/-- Closure of `commProd` values under group inversion via `⁅a, b⁆⁻¹ = ⁅b, a⁆`
(`\label{thm:gs-shl-perfect}`). -/
theorem exists_commProd_inv {G : Type*} [Group G] (L : List (G × G)) :
    ∃ L' : List (G × G), commProd L' = (commProd L)⁻¹ := by
  induction L with
  | nil => exact ⟨[], by simp⟩
  | cons p L ih =>
    obtain ⟨L', hL'⟩ := ih
    refine ⟨L' ++ [(p.2, p.1)], ?_⟩
    simp only [commProd_append, hL', commProd_cons, commProd_nil, mul_one, mul_inv_rev,
      commutatorElement_inv]

private theorem exists_third_fin {N : ℕ} (hN : 3 ≤ N) (i j : Fin N) :
    ∃ l : Fin N, l ≠ i ∧ l ≠ j := by
  by_cases h0 : i.1 ≠ 0 ∧ j.1 ≠ 0
  · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
    · exact fun h ↦ h0.1 (congrArg Fin.val h).symm
    · exact fun h ↦ h0.2 (congrArg Fin.val h).symm
  · by_cases h1 : i.1 ≠ 1 ∧ j.1 ≠ 1
    · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
      · exact fun h ↦ h1.1 (congrArg Fin.val h).symm
      · exact fun h ↦ h1.2 (congrArg Fin.val h).symm
    · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
      · intro h
        have hv : (2 : ℕ) = i.1 := congrArg Fin.val h
        omega
      · intro h
        have hv : (2 : ℕ) = j.1 := congrArg Fin.val h
        omega

/-- Every elementary Steinberg generator `x_{ij}(r)` in `PureSteinberg N R` (`3 ≤ N`) is a single
commutator `[x_{il}(r), x_{lj}(1)]` (`\label{thm:gs-shl-perfect}`). -/
theorem steinbergGen_eq_commutator {N : ℕ} (hN : 3 ≤ N) (R : Type) [CommRing R]
    {i j : Fin N} (hij : i ≠ j) (r : R) :
    ∃ u v : PureSteinberg N R, ⁅u, v⁆ = steinbergGenOf N R hij r := by
  obtain ⟨l, hli, hlj⟩ := exists_third_fin hN i j
  have hil : i ≠ l := hli.symm
  refine ⟨steinbergGenOf N R hil r, steinbergGenOf N R hlj 1, ?_⟩
  let w : FreeGroup (SteinbergGen N R) :=
    ⁅FreeGroup.of (SteinbergGen.mk i l hil r),
      FreeGroup.of (SteinbergGen.mk l j hlj 1)⁆ *
      (FreeGroup.of (SteinbergGen.mk i j hij (r * 1)))⁻¹
  have hw : w ∈ steinbergRels N R :=
    Or.inr ⟨i, l, j, hil, hlj, hij, r, 1, rfl⟩
  have hrel : PresentedGroup.mk (steinbergRels N R) w = 1 :=
    (QuotientGroup.eq_one_iff w).mpr (Subgroup.subset_normalClosure hw)
  simp only [w, map_mul, map_inv, map_commutatorElement, mul_one] at hrel
  have hmk : ∀ x : SteinbergGen N R,
      PresentedGroup.mk (steinbergRels N R) (FreeGroup.of x) = PresentedGroup.of x :=
    fun _ ↦ rfl
  rw [hmk, hmk, hmk] at hrel
  exact mul_inv_eq_one.mp hrel

/-- Perfectness in commutator-list form: for `3 ≤ N`, every element of `PureSteinberg N R` is a
product `commProd L` of commutators in `PureSteinberg N R` (`\label{thm:gs-shl-perfect}`). -/
theorem exists_commProd_steinberg {N : ℕ} (hN : 3 ≤ N) (R : Type) [CommRing R]
    (s : PureSteinberg N R) :
    ∃ L : List (PureSteinberg N R × PureSteinberg N R), commProd L = s := by
  refine QuotientGroup.induction_on s fun w ↦ ?_
  change ∃ L : List (PureSteinberg N R × PureSteinberg N R),
    commProd L = PresentedGroup.mk (steinbergRels N R) w
  refine FreeGroup.induction_on w ?_ (fun g ↦ ?_) (fun g ih ↦ ?_) (fun x y ihx ihy ↦ ?_)
  · refine ⟨[], ?_⟩
    rw [commProd_nil, map_one]
    rfl
  · obtain ⟨u, v, huv⟩ := steinbergGen_eq_commutator hN R g.neIdx g.val
    refine ⟨[(u, v)], ?_⟩
    rw [commProd_cons, commProd_nil, mul_one, huv]
    rfl
  · obtain ⟨L, hL⟩ := ih
    obtain ⟨L', hL'⟩ := exists_commProd_inv L
    refine ⟨L', ?_⟩
    rw [map_inv, ← hL, hL']
    rfl
  · obtain ⟨Lx, hLx⟩ := ihx
    obtain ⟨Ly, hLy⟩ := ihy
    refine ⟨Lx ++ Ly, ?_⟩
    rw [map_mul, ← hLx, ← hLy, commProd_append]
    rfl

/-! ### 2. Normalized Elementary Section, Deviation Functional, and Transgressed `2`-Cocycle -/

/-- Canonical group homomorphism `PureSteinberg N R →* elemSubgroup N R` obtained by corestricting
`steinbergToSpecial N R` onto its range (`\label{def:gs-shl-cocycle}`). -/
@[expose]
def elemProj (N : ℕ) (R : Type) [CommRing R] :
    PureSteinberg N R →* elemSubgroup N R where
  toFun s := ⟨steinbergToSpecial N R s, mem_elemSubgroup.mpr ⟨s, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)

/-- Underlying `SL_N(R)` matrix of `elemProj N R s` (`\label{def:gs-shl-cocycle}`). -/
@[simp]
theorem val_elemProj_apply (N : ℕ) (R : Type) [CommRing R] (s : PureSteinberg N R) :
    (elemProj N R s : Matrix.SpecialLinearGroup (Fin N) R) = steinbergToSpecial N R s :=
  rfl

/-- Surjectivity of `elemProj N R : PureSteinberg N R →* elemSubgroup N R`
(`\label{thm:gs-shl-cocycle}`). -/
theorem elemProj_surjective (N : ℕ) (R : Type) [CommRing R] :
    Function.Surjective (elemProj N R) := by
  intro g
  obtain ⟨s, hs⟩ := mem_elemSubgroup.mp g.2
  exact ⟨s, Subtype.ext hs⟩

/-- Kernel characterization `s ∈ PureTameKer N R ↔ elemProj N R s = 1`
(`\label{thm:gs-shl-cocycle}`). -/
theorem mem_pureTameKer_iff_elemProj (N : ℕ) (R : Type) [CommRing R]
    (s : PureSteinberg N R) :
    s ∈ PureTameKer N R ↔ elemProj N R s = 1 := by
  rw [mem_pureTameKer, Subtype.ext_iff, val_elemProj_apply]
  rfl

/-- Normalized set-theoretic section `elemSubgroup N R → PureSteinberg N R` of `elemProj N R`
sending `1` to `1` (`\label{def:gs-shl-cocycle}`). -/
@[expose]
def elemSec (N : ℕ) (R : Type) [CommRing R]
    (x : elemSubgroup N R) : PureSteinberg N R :=
  @dite (PureSteinberg N R) (x = 1) (Classical.propDecidable (x = 1))
    (fun _ ↦ 1)
    (fun _ ↦ Classical.choose (elemProj_surjective N R x))

/-- Normalization `elemSec N R 1 = 1` (`\label{thm:gs-shl-cocycle}`). -/
@[simp]
theorem elemSec_one (N : ℕ) (R : Type) [CommRing R] :
    elemSec N R 1 = 1 := by
  unfold elemSec
  exact dite_eq_left_of_eq_true (eq_true rfl)

/-- Right-inverse identity `elemProj N R (elemSec N R x) = x` (`\label{thm:gs-shl-cocycle}`). -/
@[simp]
theorem elemProj_elemSec (N : ℕ) (R : Type) [CommRing R]
    (x : elemSubgroup N R) :
    elemProj N R (elemSec N R x) = x := by
  unfold elemSec
  by_cases hx : x = 1
  · rw [dite_eq_left_of_eq_true (eq_true hx), hx, map_one]
  · rw [dite_eq_right_of_eq_false (eq_false hx)]
    exact Classical.choose_spec (elemProj_surjective N R x)

/-- Tame-kernel membership `s * (elemSec N R (elemProj N R s))⁻¹ ∈ PureTameKer N R` of the section
deviation (`\label{thm:gs-shl-cocycle}`). -/
theorem mul_inv_elemSec_mem_ker (N : ℕ) (R : Type) [CommRing R] (s : PureSteinberg N R) :
    s * (elemSec N R (elemProj N R s))⁻¹ ∈ PureTameKer N R := by
  rw [mem_pureTameKer_iff_elemProj, map_mul, map_inv, elemProj_elemSec, mul_inv_cancel]

/-- Section-deviation map `s ↦ toAdd (φ (s * (elemSec (elemProj s))⁻¹))` evaluating a homomorphism
`φ : PureTameKer N R →* Multiplicative A` against `elemSec N R`
(`\label{def:gs-shl-cocycle}`). -/
@[expose]
def tameDev {N : ℕ} {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    (φ : PureTameKer N R →* Multiplicative A) (s : PureSteinberg N R) : A :=
  Multiplicative.toAdd
    (φ ⟨s * (elemSec N R (elemProj N R s))⁻¹, mul_inv_elemSec_mem_ker N R s⟩)

/-- Factor-set inhomogeneous `2`-cochain `(x, y) ↦ tameDev φ (elemSec x * elemSec y)` on
`elemSubgroup N R` (`\label{def:gs-shl-cocycle}`). -/
@[expose]
def elemCocycle {N : ℕ} {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    (φ : PureTameKer N R →* Multiplicative A) (p : elemSubgroup N R × elemSubgroup N R) : A :=
  tameDev φ (elemSec N R p.1 * elemSec N R p.2)

/-- Unfolding formula for `elemCocycle φ (x, y)` (`\label{def:gs-shl-cocycle}`). -/
theorem elemCocycle_apply {N : ℕ} {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    (φ : PureTameKer N R →* Multiplicative A) (x y : elemSubgroup N R) :
    elemCocycle φ (x, y) = tameDev φ (elemSec N R x * elemSec N R y) :=
  rfl

/-- Vanishing of `tameDev φ` along the section `elemSec N R` (`\label{thm:gs-shl-cocycle}`). -/
@[simp]
theorem tameDev_elemSec {N : ℕ} {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    (φ : PureTameKer N R →* Multiplicative A) (x : elemSubgroup N R) :
    tameDev φ (elemSec N R x) = 0 := by
  unfold tameDev
  have h1 : (⟨elemSec N R x * (elemSec N R (elemProj N R (elemSec N R x)))⁻¹,
      mul_inv_elemSec_mem_ker N R (elemSec N R x)⟩ : PureTameKer N R) = 1 := by
    apply Subtype.ext
    change elemSec N R x * (elemSec N R (elemProj N R (elemSec N R x)))⁻¹ = 1
    rw [elemProj_elemSec, mul_inv_cancel]
  rw [h1, map_one]
  rfl

/-- Normalization `tameDev φ 1 = 0` (`\label{thm:gs-shl-cocycle}`). -/
@[simp]
theorem tameDev_one {N : ℕ} {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    (φ : PureTameKer N R →* Multiplicative A) :
    tameDev φ 1 = 0 := by
  rw [← elemSec_one N R]
  exact tameDev_elemSec φ 1

/-- Restriction identity `tameDev φ k.1 = Multiplicative.toAdd (φ k)` on `PureTameKer N R`
(`\label{thm:gs-shl-cocycle}`). -/
@[simp]
theorem tameDev_of_mem_ker {N : ℕ} {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    (φ : PureTameKer N R →* Multiplicative A) (k : PureTameKer N R) :
    tameDev φ k.1 = Multiplicative.toAdd (φ k) := by
  unfold tameDev
  congr 2
  apply Subtype.ext
  have hk : elemProj N R k.1 = 1 := (mem_pureTameKer_iff_elemProj N R k.1).mp k.2
  change k.1 * (elemSec N R (elemProj N R k.1))⁻¹ = k.1
  rw [hk, elemSec_one, inv_one, mul_one]

/-- Left normalization `elemCocycle φ (1, y) = 0` (`\label{thm:gs-shl-cocycle}`). -/
@[simp]
theorem elemCocycle_one_left {N : ℕ} {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    (φ : PureTameKer N R →* Multiplicative A) (y : elemSubgroup N R) :
    elemCocycle φ (1, y) = 0 := by
  rw [elemCocycle_apply, elemSec_one, one_mul, tameDev_elemSec]

/-- Right normalization `elemCocycle φ (x, 1) = 0` (`\label{thm:gs-shl-cocycle}`). -/
@[simp]
theorem elemCocycle_one_right {N : ℕ} {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    (φ : PureTameKer N R →* Multiplicative A) (x : elemSubgroup N R) :
    elemCocycle φ (x, 1) = 0 := by
  rw [elemCocycle_apply, elemSec_one, mul_one, tameDev_elemSec]

/-- Cocycle product law for `tameDev φ` under `PureSteinberg N R`-conjugation invariance of `φ`
(`\label{thm:gs-shl-cocycle}`). -/
theorem tameDev_mul {N : ℕ} {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    (φ : PureTameKer N R →* Multiplicative A)
    (hConj : ∀ (s : PureSteinberg N R) (k : PureTameKer N R),
      ∀ hk : s * k.1 * s⁻¹ ∈ PureTameKer N R, φ ⟨s * k.1 * s⁻¹, hk⟩ = φ k)
    (s₁ s₂ : PureSteinberg N R) :
    tameDev φ (s₁ * s₂) =
      tameDev φ s₁ + tameDev φ s₂ +
        elemCocycle φ (elemProj N R s₁, elemProj N R s₂) := by
  let x₁ := elemProj N R s₁
  let x₂ := elemProj N R s₂
  let k₁ : PureTameKer N R := ⟨s₁ * (elemSec N R x₁)⁻¹, mul_inv_elemSec_mem_ker N R s₁⟩
  let k₂ : PureTameKer N R := ⟨s₂ * (elemSec N R x₂)⁻¹, mul_inv_elemSec_mem_ker N R s₂⟩
  let d : PureTameKer N R := ⟨elemSec N R x₁ * elemSec N R x₂ *
    (elemSec N R (elemProj N R (elemSec N R x₁ * elemSec N R x₂)))⁻¹,
    mul_inv_elemSec_mem_ker N R (elemSec N R x₁ * elemSec N R x₂)⟩
  have hsec12 : elemProj N R (elemSec N R x₁ * elemSec N R x₂) = x₁ * x₂ := by
    rw [map_mul, elemProj_elemSec, elemProj_elemSec]
  have hk2_conj : elemSec N R x₁ * k₂.1 * (elemSec N R x₁)⁻¹ ∈ PureTameKer N R := by
    rw [mem_pureTameKer_iff_elemProj, map_mul, map_mul, map_inv,
      (mem_pureTameKer_iff_elemProj N R k₂.1).mp k₂.2, mul_one, mul_inv_cancel]
  let k₂' : PureTameKer N R := ⟨elemSec N R x₁ * k₂.1 * (elemSec N R x₁)⁻¹, hk2_conj⟩
  have hprod : (⟨s₁ * s₂ * (elemSec N R (elemProj N R (s₁ * s₂)))⁻¹,
      mul_inv_elemSec_mem_ker N R (s₁ * s₂)⟩ : PureTameKer N R) = k₁ * k₂' * d := by
    apply Subtype.ext
    change s₁ * s₂ * (elemSec N R (elemProj N R (s₁ * s₂)))⁻¹ = k₁.1 * k₂'.1 * d.1
    dsimp only [k₁, k₂', k₂, d]
    have hm : elemProj N R (s₁ * s₂) = x₁ * x₂ := map_mul (elemProj N R) s₁ s₂
    rw [hm, hsec12]
    group
  unfold tameDev elemCocycle
  change Multiplicative.toAdd (φ ⟨s₁ * s₂ * (elemSec N R (elemProj N R (s₁ * s₂)))⁻¹, _⟩) =
    Multiplicative.toAdd (φ k₁) + Multiplicative.toAdd (φ k₂) + Multiplicative.toAdd (φ d)
  rw [hprod, map_mul φ, map_mul φ, hConj (elemSec N R x₁) k₂ hk2_conj]
  rfl

/-- Inversion formula for `tameDev φ` under `PureSteinberg N R`-conjugation invariance of `φ`
(`\label{thm:gs-shl-cocycle}`). -/
theorem tameDev_inv {N : ℕ} {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    (φ : PureTameKer N R →* Multiplicative A)
    (hConj : ∀ (s : PureSteinberg N R) (k : PureTameKer N R),
      ∀ hk : s * k.1 * s⁻¹ ∈ PureTameKer N R, φ ⟨s * k.1 * s⁻¹, hk⟩ = φ k)
    (s : PureSteinberg N R) :
    tameDev φ s⁻¹ =
      -tameDev φ s - elemCocycle φ (elemProj N R s, (elemProj N R s)⁻¹) := by
  have h := tameDev_mul φ hConj s s⁻¹
  rw [mul_inv_cancel, tameDev_one, map_inv] at h
  calc tameDev φ s⁻¹
    _ = (tameDev φ s + tameDev φ s⁻¹ +
          elemCocycle φ (elemProj N R s, (elemProj N R s)⁻¹)) -
        tameDev φ s - elemCocycle φ (elemProj N R s, (elemProj N R s)⁻¹) := by abel
    _ = 0 - tameDev φ s - elemCocycle φ (elemProj N R s, (elemProj N R s)⁻¹) := by rw [← h]
    _ = -tameDev φ s - elemCocycle φ (elemProj N R s, (elemProj N R s)⁻¹) := by abel

/-- Commutator evaluation of `tameDev φ` in terms of `elemCocycle φ` on projected elements in
`elemSubgroup N R` (`\label{thm:gs-shl-cocycle}`). -/
theorem tameDev_commutator {N : ℕ} {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    (φ : PureTameKer N R →* Multiplicative A)
    (hConj : ∀ (s : PureSteinberg N R) (k : PureTameKer N R),
      ∀ hk : s * k.1 * s⁻¹ ∈ PureTameKer N R, φ ⟨s * k.1 * s⁻¹, hk⟩ = φ k)
    (u v : PureSteinberg N R) :
    tameDev φ ⁅u, v⁆ =
      elemCocycle φ (elemProj N R u, elemProj N R v) +
        elemCocycle φ (elemProj N R u * elemProj N R v, (elemProj N R u)⁻¹) +
        elemCocycle φ (elemProj N R u * elemProj N R v * (elemProj N R u)⁻¹,
          (elemProj N R v)⁻¹) -
        elemCocycle φ (elemProj N R u, (elemProj N R u)⁻¹) -
        elemCocycle φ (elemProj N R v, (elemProj N R v)⁻¹) := by
  rw [commutatorElement_def,
    tameDev_mul φ hConj (u * v * u⁻¹) v⁻¹,
    tameDev_mul φ hConj (u * v) u⁻¹,
    tameDev_mul φ hConj u v,
    tameDev_inv φ hConj u,
    tameDev_inv φ hConj v]
  simp only [map_mul, map_inv]
  abel

/-- Inhomogeneous `2`-cocycle identity `f(y, z) - f(xy, z) + f(x, yz) - f(x, y) = 0` for
`elemCocycle φ` (`\label{thm:gs-shl-cocycle}`). -/
theorem elemCocycle_two_cocycle {N : ℕ} {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    (φ : PureTameKer N R →* Multiplicative A)
    (hConj : ∀ (s : PureSteinberg N R) (k : PureTameKer N R),
      ∀ hk : s * k.1 * s⁻¹ ∈ PureTameKer N R, φ ⟨s * k.1 * s⁻¹, hk⟩ = φ k)
    (x y z : elemSubgroup N R) :
    elemCocycle φ (y, z) - elemCocycle φ (x * y, z) +
      elemCocycle φ (x, y * z) - elemCocycle φ (x, y) = 0 := by
  have hlhs := tameDev_mul φ hConj (elemSec N R x * elemSec N R y) (elemSec N R z)
  have hrhs := tameDev_mul φ hConj (elemSec N R x) (elemSec N R y * elemSec N R z)
  rw [map_mul, elemProj_elemSec, elemProj_elemSec, elemProj_elemSec, tameDev_elemSec] at hlhs hrhs
  change _ = elemCocycle φ (x, y) + 0 + elemCocycle φ (x * y, z) at hlhs
  change _ = 0 + elemCocycle φ (y, z) + elemCocycle φ (x, y * z) at hrhs
  have heq : elemCocycle φ (x, y) + elemCocycle φ (x * y, z) =
      elemCocycle φ (y, z) + elemCocycle φ (x, y * z) := by
    calc elemCocycle φ (x, y) + elemCocycle φ (x * y, z)
      _ = elemCocycle φ (x, y) + 0 + elemCocycle φ (x * y, z) := by abel
      _ = tameDev φ (elemSec N R x * elemSec N R y * elemSec N R z) := hlhs.symm
      _ = tameDev φ (elemSec N R x * (elemSec N R y * elemSec N R z)) := by rw [mul_assoc]
      _ = 0 + elemCocycle φ (y, z) + elemCocycle φ (x, y * z) := hrhs
      _ = elemCocycle φ (y, z) + elemCocycle φ (x, y * z) := by abel
  calc elemCocycle φ (y, z) - elemCocycle φ (x * y, z) +
        elemCocycle φ (x, y * z) - elemCocycle φ (x, y)
    _ = (elemCocycle φ (y, z) + elemCocycle φ (x, y * z)) -
          (elemCocycle φ (x, y) + elemCocycle φ (x * y, z)) := by abel
    _ = 0 := sub_eq_zero.mpr heq.symm

private theorem barEdgeBdry_single {G : Type} [Group G] (p : G × G) :
    barEdgeBdry G (Finsupp.single p 1) =
      Finsupp.single p.2 1 - Finsupp.single (p.1 * p.2) 1 + Finsupp.single p.1 1 := by
  change (Finsupp.linearCombination ℤ _) (Finsupp.single p 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

private theorem barFaceBdry_single {G : Type} [Group G] (t : G × G × G) :
    barFaceBdry G (Finsupp.single t 1) =
      Finsupp.single (t.2.1, t.2.2) 1 - Finsupp.single (t.1 * t.2.1, t.2.2) 1 +
        Finsupp.single (t.1, t.2.1 * t.2.2) 1 - Finsupp.single (t.1, t.2.1) 1 := by
  change (Finsupp.linearCombination ℤ _) (Finsupp.single t 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- Additive `2`-chain evaluation homomorphism `((elemSubgroup N R × elemSubgroup N R) →₀ ℤ) →+ A`
induced by `elemCocycle φ` (`\label{def:gs-shl-cocycle}`). -/
@[expose]
def cocycleChainHom {N : ℕ} {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    (φ : PureTameKer N R →* Multiplicative A) :
    ((elemSubgroup N R × elemSubgroup N R) →₀ ℤ) →+ A :=
  (Finsupp.linearCombination ℤ (elemCocycle φ)).toAddMonoidHom

/-- Evaluation of `cocycleChainHom φ` on a basis `2`-chain `Finsupp.single p 1`
(`\label{thm:gs-shl-cocycle}`). -/
@[simp]
theorem cocycleChainHom_single {N : ℕ} {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    (φ : PureTameKer N R →* Multiplicative A) (p : elemSubgroup N R × elemSubgroup N R) :
    cocycleChainHom φ (Finsupp.single p 1) = elemCocycle φ p := by
  unfold cocycleChainHom
  simp only [LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, one_smul]

/-- Vanishing of `cocycleChainHom φ` on `3`-boundaries `barFaceBdry (elemSubgroup N R)`
(`\label{thm:gs-shl-cocycle}`). -/
theorem cocycleChainHom_comp_face {N : ℕ} {R : Type} [CommRing R]
    {A : Type} [AddCommGroup A] (φ : PureTameKer N R →* Multiplicative A)
    (hConj : ∀ (s : PureSteinberg N R) (k : PureTameKer N R),
      ∀ hk : s * k.1 * s⁻¹ ∈ PureTameKer N R, φ ⟨s * k.1 * s⁻¹, hk⟩ = φ k) :
    (cocycleChainHom φ).comp (barFaceBdry (elemSubgroup N R)) = 0 := by
  refine Finsupp.addHom_ext' fun t ↦ AddMonoidHom.ext_int ?_
  change cocycleChainHom φ (barFaceBdry (elemSubgroup N R) (Finsupp.single t 1)) = 0
  rw [barFaceBdry_single, map_sub, map_add, map_sub, cocycleChainHom_single,
    cocycleChainHom_single, cocycleChainHom_single, cocycleChainHom_single]
  exact elemCocycle_two_cocycle φ hConj t.1 t.2.1 t.2.2

/-- Transgressed degree-two homology homomorphism `BarHomGroup (elemSubgroup N R) →+ A` induced on
bar `2`-cycles modulo `barFaceBdry` by `cocycleChainHom φ` (`\label{def:gs-shl-cocycle}`). -/
@[expose]
def cocycleBarHom {N : ℕ} {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    (φ : PureTameKer N R →* Multiplicative A)
    (hConj : ∀ (s : PureSteinberg N R) (k : PureTameKer N R),
      ∀ hk : s * k.1 * s⁻¹ ∈ PureTameKer N R, φ ⟨s * k.1 * s⁻¹, hk⟩ = φ k) :
    BarHomGroup (elemSubgroup N R) →+ A :=
  QuotientAddGroup.lift
    ((barFaceBdry (elemSubgroup N R)).range.comap (barEdgeBdry (elemSubgroup N R)).ker.subtype)
    ((cocycleChainHom φ).comp (barEdgeBdry (elemSubgroup N R)).ker.subtype)
    (by
      rintro z ⟨w, hw⟩
      have hw' : barFaceBdry (elemSubgroup N R) w = z.1 := hw
      change cocycleChainHom φ z.1 = 0
      rw [← hw']
      exact DFunLike.congr_fun (cocycleChainHom_comp_face φ hConj) w)

/-- Evaluation of `cocycleBarHom φ hConj` on the homology class of a bar `2`-cycle `z`
(`\label{thm:gs-shl-cocycle}`). -/
@[simp]
theorem cocycleBarHom_mk {N : ℕ} {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    (φ : PureTameKer N R →* Multiplicative A)
    (hConj : ∀ (s : PureSteinberg N R) (k : PureTameKer N R),
      ∀ hk : s * k.1 * s⁻¹ ∈ PureTameKer N R, φ ⟨s * k.1 * s⁻¹, hk⟩ = φ k)
    (z : (barEdgeBdry (elemSubgroup N R)).ker) :
    cocycleBarHom φ hConj
        (QuotientAddGroup.mk
          (s := (barFaceBdry (elemSubgroup N R)).range.addSubgroupOf
            (barEdgeBdry (elemSubgroup N R)).ker) z) =
      cocycleChainHom φ z.1 :=
  rfl

/-! ### 3. Telescoping Commutator Bar `2`-Chains and the Schur–Hopf Lift  -/

/-- Normalized single-commutator step `2`-chain in `(G × G) →₀ ℤ` whose inhomogeneous boundary
telescopes to `[q] - [⁅a, b⁆ * q]` (`\label{def:gs-shl-telescope}`). -/
@[expose]
def commStepChain {G : Type} [Group G] (a b q : G) : (G × G) →₀ ℤ :=
  Finsupp.single (a, b) 1 + Finsupp.single (a * b, a⁻¹) 1 +
    Finsupp.single (a * b * a⁻¹, b⁻¹) 1 -
    Finsupp.single (a, a⁻¹) 1 - Finsupp.single (b, b⁻¹) 1 +
    Finsupp.single (⁅a, b⁆, q) 1 -
    Finsupp.single (1, 1) 1 - Finsupp.single (1, 1) 1

/-- Vanishing `commStepChain 1 1 1 = 0` at trivial arguments (`\label{def:gs-shl-telescope}`).
-/
@[simp]
theorem commStepChain_ones {G : Type} [Group G] :
    commStepChain (1 : G) 1 1 = 0 := by
  unfold commStepChain
  simp only [mul_one, inv_one, commutatorElement_one_right]
  abel

/-- Telescoping degree-two boundary identity `∂₂(commStepChain a b q) = [q] - [⁅a, b⁆ * q]`
(`\label{thm:gs-shl-main}`). -/
theorem barEdgeBdry_commStepChain {G : Type} [Group G] (a b q : G) :
    barEdgeBdry G (commStepChain a b q) =
      Finsupp.single q 1 - Finsupp.single (⁅a, b⁆ * q) 1 := by
  unfold commStepChain
  simp only [map_add, map_sub, barEdgeBdry_single, mul_inv_cancel, one_mul,
    ← commutatorElement_def]
  abel

/-- Telescoping cocycle evaluation on `commStepChain` for lifted elements `u, v, w` in
`PureSteinberg N R` (`\label{thm:gs-shl-main}`). -/
theorem cocycleChainHom_commStepChain {N : ℕ} {R : Type} [CommRing R]
    {A : Type} [AddCommGroup A] (φ : PureTameKer N R →* Multiplicative A)
    (hConj : ∀ (s : PureSteinberg N R) (k : PureTameKer N R),
      ∀ hk : s * k.1 * s⁻¹ ∈ PureTameKer N R, φ ⟨s * k.1 * s⁻¹, hk⟩ = φ k)
    (u v w : PureSteinberg N R) :
    cocycleChainHom φ
        (commStepChain (elemProj N R u) (elemProj N R v) (elemProj N R w)) =
      tameDev φ (⁅u, v⁆ * w) - tameDev φ w := by
  unfold commStepChain
  simp only [map_add, map_sub, cocycleChainHom_single, elemCocycle_one_left]
  rw [tameDev_mul φ hConj ⁅u, v⁆ w, tameDev_commutator φ hConj u v, map_commutatorElement]
  abel

/-- Iterated inhomogeneous `2`-chain in `(elemSubgroup N R × elemSubgroup N R) →₀ ℤ` associated to
a commutator list in `PureSteinberg N R` (`\label{def:gs-shl-telescope}`). -/
@[expose]
def commListChain {N : ℕ} {R : Type} [CommRing R] :
    List (PureSteinberg N R × PureSteinberg N R) →
      ((elemSubgroup N R × elemSubgroup N R) →₀ ℤ)
  | [] => 0
  | p :: L =>
      commStepChain (elemProj N R p.1) (elemProj N R p.2) (elemProj N R (commProd L)) +
        commListChain L

/-- Empty list evaluation `commListChain [] = 0` (`\label{def:gs-shl-telescope}`). -/
@[simp]
theorem commListChain_nil {N : ℕ} {R : Type} [CommRing R] :
    commListChain ([] : List (PureSteinberg N R × PureSteinberg N R)) = 0 :=
  rfl

/-- Cons recurrence for `commListChain` (`\label{def:gs-shl-telescope}`). -/
@[simp]
theorem commListChain_cons {N : ℕ} {R : Type} [CommRing R]
    (p : PureSteinberg N R × PureSteinberg N R)
    (L : List (PureSteinberg N R × PureSteinberg N R)) :
    commListChain (p :: L) =
      commStepChain (elemProj N R p.1) (elemProj N R p.2) (elemProj N R (commProd L)) +
        commListChain L :=
  rfl

/-- Global boundary telescoping `∂₂(commListChain L) = [1] - [elemProj (commProd L)]`
(`\label{thm:gs-shl-main}`). -/
theorem barEdgeBdry_commListChain {N : ℕ} {R : Type} [CommRing R]
    (L : List (PureSteinberg N R × PureSteinberg N R)) :
    barEdgeBdry (elemSubgroup N R) (commListChain L) =
      Finsupp.single 1 1 - Finsupp.single (elemProj N R (commProd L)) 1 := by
  induction L with
  | nil =>
      rw [commListChain_nil, commProd_nil, map_zero, map_one, sub_self]
  | cons p L ih =>
      rw [commListChain_cons, commProd_cons, map_add, barEdgeBdry_commStepChain, ih,
        map_mul, map_commutatorElement]
      abel

/-- Global cocycle evaluation `cocycleChainHom φ (commListChain L) = tameDev φ (commProd L)`
(`\label{thm:gs-shl-main}`). -/
theorem cocycleChainHom_commListChain {N : ℕ} {R : Type} [CommRing R]
    {A : Type} [AddCommGroup A] (φ : PureTameKer N R →* Multiplicative A)
    (hConj : ∀ (s : PureSteinberg N R) (k : PureTameKer N R),
      ∀ hk : s * k.1 * s⁻¹ ∈ PureTameKer N R, φ ⟨s * k.1 * s⁻¹, hk⟩ = φ k)
    (L : List (PureSteinberg N R × PureSteinberg N R)) :
    cocycleChainHom φ (commListChain L) = tameDev φ (commProd L) := by
  induction L with
  | nil =>
      rw [commListChain_nil, commProd_nil, map_zero, tameDev_one]
  | cons p L ih =>
      rw [commListChain_cons, commProd_cons, map_add, cocycleChainHom_commStepChain φ hConj, ih]
      abel

/-- For `3 ≤ N`, every value `Multiplicative.toAdd (φ k)` (`k : PureTameKer N R`) of a
`PureSteinberg N R`-conjugation-invariant homomorphism `φ` lies in `(cocycleBarHom φ hConj).range`
(`\label{thm:gs-shl-main}`). -/
theorem mem_range_cocycleBarHom (R : Type) [CommRing R] {N : ℕ} (hN : 3 ≤ N)
    (A : Type) [AddCommGroup A] (φ : PureTameKer N R →* Multiplicative A)
    (hConj : ∀ (s : PureSteinberg N R) (k : PureTameKer N R),
      ∀ hk : s * k.1 * s⁻¹ ∈ PureTameKer N R, φ ⟨s * k.1 * s⁻¹, hk⟩ = φ k)
    (k : PureTameKer N R) :
    Multiplicative.toAdd (φ k) ∈ (cocycleBarHom φ hConj).range := by
  obtain ⟨L, hL⟩ := exists_commProd_steinberg hN R k.1
  have hk1 : elemProj N R (commProd L) = 1 := by
    rw [hL]
    exact (mem_pureTameKer_iff_elemProj N R k.1).mp k.2
  have hker : commListChain L ∈ (barEdgeBdry (elemSubgroup N R)).ker := by
    rw [AddMonoidHom.mem_ker, barEdgeBdry_commListChain, hk1, sub_self]
  let z : (barEdgeBdry (elemSubgroup N R)).ker := ⟨commListChain L, hker⟩
  refine ⟨QuotientAddGroup.mk
    (s := (barFaceBdry (elemSubgroup N R)).range.addSubgroupOf (barEdgeBdry (elemSubgroup N R)).ker)
    z, ?_⟩
  rw [cocycleBarHom_mk, cocycleChainHom_commListChain φ hConj L, hL, tameDev_of_mem_ker φ k]


/-- **Schur–Hopf Universal Central-Extension Bar Homology Lift**: every
`PureSteinberg N R`-conjugation-invariant homomorphism `φ : PureTameKer N R →* Multiplicative A`
(`3 ≤ N`) extends in range to an additive homomorphism `BarHomGroup (elemSubgroup N R) →+ A`
(`\label{thm:gs-shl-main}`). -/
theorem exists_barHom_extension (R : Type) [CommRing R] {N : ℕ} (hN : 3 ≤ N)
    (A : Type) [AddCommGroup A] (φ : PureTameKer N R →* Multiplicative A)
    (hConj : ∀ (s : PureSteinberg N R) (k : PureTameKer N R),
      ∀ hk : s * k.1 * s⁻¹ ∈ PureTameKer N R, φ ⟨s * k.1 * s⁻¹, hk⟩ = φ k) :
    ∃ ψ : BarHomGroup (elemSubgroup N R) →+ A,
      ∀ k : PureTameKer N R, Multiplicative.toAdd (φ k) ∈ ψ.range :=
  ⟨cocycleBarHom φ hConj, mem_range_cocycleBarHom R hN A φ hConj⟩

/-- Closed ground witness over `ℤ` exercising `exists_barHom_extension`
(`\label{prop:gs-shl-ground}`).
-/
theorem ground_schur_hopf_lift :
    ∃ ψ : BarHomGroup (elemSubgroup 3 ℤ) →+ ℤ,
      (0 : ℤ) ∈ ψ.range := by
  obtain ⟨ψ, hψ⟩ := exists_barHom_extension ℤ (by norm_num : 3 ≤ 3) ℤ 1 (fun _ _ _ ↦ rfl)
  exact ⟨ψ, hψ 1⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.SchurHopfLift

end
