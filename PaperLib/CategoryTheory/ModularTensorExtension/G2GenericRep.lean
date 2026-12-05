module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2LusztigWeyl

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic Representation Theory of $U_v(\mathfrak{g}_2)$ on Tensor Powers

Over the generic function field $K = \mathbb{C}(X)$ (`RatFunc ℂ`) with parameter `g2RatParam`,
this module develops the semisimple representation theory of tensor powers
$P_n = V(\omega_1)^{\otimes n}$:

- Generic injectivity of the central character pair `(g2Char1, g2Char2)` on all dominant weights
  `ℕ × ℕ` (`g2Char_pair_inj_rat`), deduced from `g2Char_pair_inj_on_closedAlcove`.
- Submodules `G2PowSubmod n`, orthogonal complement `G2PowSubmod.orth`, and orthogonal Lusztig
  projection `G2PowSubmod.proj : G2LusModHom g2RatParam n n`.
- Highest-weight irreducibles `IsHWIrred n μ U`, weight bounds via `g2Height` and `g2Len`,
  $1$-dimensionality of the highest-weight space, Schur's lemma, uniqueness up to explicit
  `G2LusModHom` isomorphism (`isHWIrred_iso`), and complete reducibility
  (`exists_orth_decomp_irred`).
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section GenericRep

open scoped LaurentPolynomial

/-! ### 1. Generic Tensor-Power Modules, Length Functional, and Central Operators -/

/-- The generic tensor power $P_n = V(\omega_1)^{\otimes n}$ over `RatFunc ℂ`. -/
noncomputable abbrev g2RatMod (n : ℕ) : G2WeightMod (RatFunc ℂ) g2RatParam :=
  g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n

/-- Weight length functional $L(a_1, a_2) = a_1 + 2 a_2$ on the $\mathfrak{g}_2$ weight lattice
(coinciding with $\langle \mu, \theta^\vee \rangle$ for the highest short/long root alcove). -/
def g2Len (μ : ℤ × ℤ) : ℤ := μ.1 + 2 * μ.2

/-- Natural-number weight length $L(a_1, a_2) = a_1 + 2 a_2$ on dominant weights `ℕ × ℕ`. -/
def g2LenNat (μ : ℕ × ℕ) : ℕ := μ.1 + 2 * μ.2

@[simp] lemma g2Len_zero : g2Len (0, 0) = 0 := rfl

lemma g2Len_add (μ ν : ℤ × ℤ) : g2Len (μ + ν) = g2Len μ + g2Len ν := by
  simp only [g2Len, Prod.fst_add, Prod.snd_add]; ring

lemma g2Len_sub (μ ν : ℤ × ℤ) : g2Len (μ - ν) = g2Len μ - g2Len ν := by
  simp only [g2Len, Prod.fst_sub, Prod.snd_sub]; ring

lemma g2Len_simpleRoot_zero : g2Len (g2SimpleRoot 0) = 0 := by rw [g2SimpleRoot_zero]; rfl

lemma g2Len_simpleRoot_one : g2Len (g2SimpleRoot 1) = 1 := by rw [g2SimpleRoot_one]; rfl

lemma g2Len_natPair (μ : ℕ × ℕ) :
    g2Len ((μ.1 : ℤ), (μ.2 : ℤ)) = (g2LenNat μ : ℤ) := by
  simp only [g2Len, g2LenNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- Fundamental central double-braid operator $C_1$ on $P_n$ over `RatFunc ℂ` as a Lusztig
morphism. -/
noncomputable def g2Char1PowHom (n : ℕ) : G2LusModHom g2RatParam n n :=
  G2LusModHom.ofRatModHom
    (g2Char1OpHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero
      (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n))

/-- Adjoint central double-braid operator $C_2$ on $P_n$ over `RatFunc ℂ` as a Lusztig
morphism. -/
noncomputable def g2Char2PowHom (n : ℕ) : G2LusModHom g2RatParam n n :=
  G2LusModHom.ofRatModHom
    (g2Char2OpHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero
      (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n))

lemma g2Char1PowHom_natural {m n : ℕ} (f : G2LusModHom g2RatParam m n) :
    f.comp (g2Char1PowHom m) = (g2Char1PowHom n).comp f := by
  apply G2LusModHom.ext
  rw [G2LusModHom.comp_toFun, G2LusModHom.comp_toFun, g2Char1PowHom, g2Char1PowHom,
    G2LusModHom.ofRatModHom_toFun, G2LusModHom.ofRatModHom_toFun]
  exact leftPartialTraceDoubleBraidHom_natural g2RatParam_valid
    (g2FundEvHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero)
    (g2FundCoevHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero)
    (f.toG2ModHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero)

lemma g2Char2PowHom_natural {m n : ℕ} (f : G2LusModHom g2RatParam m n) :
    f.comp (g2Char2PowHom m) = (g2Char2PowHom n).comp f := by
  apply G2LusModHom.ext
  rw [G2LusModHom.comp_toFun, G2LusModHom.comp_toFun, g2Char2PowHom, g2Char2PowHom,
    G2LusModHom.ofRatModHom_toFun, G2LusModHom.ofRatModHom_toFun]
  exact leftPartialTraceDoubleBraidHom_natural g2RatParam_valid
    (g2Fund2EvHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero)
    (g2AdjCoevHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero)
    (f.toG2ModHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero)

/-- A vector `x` in $P_n$ over `RatFunc ℂ` is singular of weight `μ` if it is homogeneous of
weight `μ` and annihilated by both $E_0, E_1$. -/
def IsPowSing (n : ℕ) (μ : ℤ × ℤ) (x : g2FundPowIdx n → RatFunc ℂ) : Prop :=
  (∀ p, x p ≠ 0 → g2PowWt p = μ) ∧ ∀ i : Fin 2, g2PowActE g2RatParam n i x = 0

lemma isPowSing_iff_isSingularVec {n : ℕ} {μ : ℤ × ℤ} {x : g2FundPowIdx n → RatFunc ℂ} :
    IsPowSing n μ x ↔ IsSingularVec (g2RatMod n) μ x := Iff.rfl

lemma g2Char1PowHom_singular {n : ℕ} {μ : ℤ × ℤ} {x : g2FundPowIdx n → RatFunc ℂ}
    (hx : IsPowSing n μ x) :
    (g2Char1PowHom n).toFun x = g2Char1 (g2RatParam : RatFunc ℂ) μ • x := by
  rw [g2Char1PowHom, G2LusModHom.ofRatModHom_toFun]
  exact leftPartialTraceDoubleBraid_g2FundMod_singular g2RatParam_valid
    g2RatParam_sq_add_one_ne_zero
    (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n) hx

lemma g2Char2PowHom_singular {n : ℕ} {μ : ℤ × ℤ} {x : g2FundPowIdx n → RatFunc ℂ}
    (hx : IsPowSing n μ x) :
    (g2Char2PowHom n).toFun x = g2Char2 (g2RatParam : RatFunc ℂ) μ • x := by
  let f : IsDomain ℂ → g2FundPowIdx n → RatFunc ℂ := fun p ↦
    (@g2Char2OpHom _ (@RatFunc.instField ℂ _ p) g2RatParam
      g2RatParam_valid g2RatParam_sq_add_one_ne_zero
      (@g2FundPow _ (@RatFunc.instField ℂ _ p) g2RatParam
        g2RatParam_valid g2RatParam_sq_add_one_ne_zero n)).toFun x
  have hcf : ∀ p₁ p₂, f p₁ = f p₂ := fun p₁ p₂ ↦ congrArg f (Subsingleton.elim p₁ p₂)
  rw [g2Char2PowHom, G2LusModHom.ofRatModHom_toFun]
  exact Eq.trans (hcf _ _) (leftPartialTraceDoubleBraid_g2Adj_singular g2RatParam_valid
    g2RatParam_sq_add_one_ne_zero g2RatParam_pow12_add_one_ne_zero
    (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n) hx)

lemma g2Char1_mem_laurent (μ : ℤ × ℤ) :
    g2Char1 (g2RatParam : RatFunc ℂ) μ ∈ laurentSubring g2RatParam := by
  rw [g2Char1_def]
  repeat refine (laurentSubring g2RatParam).add_mem ?_ (mem_laurentSubring_zpow g2RatParam _)
  exact (laurentSubring g2RatParam).one_mem

lemma g2Char2_mem_laurent (μ : ℤ × ℤ) :
    g2Char2 (g2RatParam : RatFunc ℂ) μ ∈ laurentSubring g2RatParam := by
  rw [g2Char2_def]
  repeat refine (laurentSubring g2RatParam).add_mem ?_ (mem_laurentSubring_zpow g2RatParam _)
  rw [show (2 : RatFunc ℂ) = 1 + 1 by ring]
  exact (laurentSubring g2RatParam).add_mem
    (laurentSubring g2RatParam).one_mem (laurentSubring g2RatParam).one_mem

lemma laurentSpec_g2Char1 {F : Type*} [Field F] (v : Fˣ) (μ : ℤ × ℤ) :
    laurentSpec v ⟨g2Char1 (g2RatParam : RatFunc ℂ) μ, g2Char1_mem_laurent μ⟩ =
      g2Char1 (v : F) μ := by
  have h1 : (⟨g2Char1 (g2RatParam : RatFunc ℂ) μ, g2Char1_mem_laurent μ⟩ :
      laurentSubring g2RatParam) =
      1 +
      ⟨(g2RatParam : RatFunc ℂ) ^ (2 * (μ.1 + 1)), mem_laurentSubring_zpow _ _⟩ +
      ⟨(g2RatParam : RatFunc ℂ) ^ (-(2 * (μ.1 + 1))), mem_laurentSubring_zpow _ _⟩ +
      ⟨(g2RatParam : RatFunc ℂ) ^ (2 * (μ.1 + 1) + 6 * (μ.2 + 1)),
        mem_laurentSubring_zpow _ _⟩ +
      ⟨(g2RatParam : RatFunc ℂ) ^ (-(2 * (μ.1 + 1) + 6 * (μ.2 + 1))),
        mem_laurentSubring_zpow _ _⟩ +
      ⟨(g2RatParam : RatFunc ℂ) ^ (4 * (μ.1 + 1) + 6 * (μ.2 + 1)),
        mem_laurentSubring_zpow _ _⟩ +
      ⟨(g2RatParam : RatFunc ℂ) ^ (-(4 * (μ.1 + 1) + 6 * (μ.2 + 1))),
        mem_laurentSubring_zpow _ _⟩ := by
    apply Subtype.ext; exact g2Char1_def (g2RatParam : RatFunc ℂ) μ
  rw [h1, g2Char1_def]
  simp only [map_add, map_one, laurentSpec_zpow]

lemma laurentSpec_g2Char2 {F : Type*} [Field F] (v : Fˣ) (μ : ℤ × ℤ) :
    laurentSpec v ⟨g2Char2 (g2RatParam : RatFunc ℂ) μ, g2Char2_mem_laurent μ⟩ =
      g2Char2 (v : F) μ := by
  have h2 : (⟨g2Char2 (g2RatParam : RatFunc ℂ) μ, g2Char2_mem_laurent μ⟩ :
      laurentSubring g2RatParam) =
      (1 + 1) +
      ⟨(g2RatParam : RatFunc ℂ) ^ (2 * (μ.1 + 1)), mem_laurentSubring_zpow _ _⟩ +
      ⟨(g2RatParam : RatFunc ℂ) ^ (-(2 * (μ.1 + 1))), mem_laurentSubring_zpow _ _⟩ +
      ⟨(g2RatParam : RatFunc ℂ) ^ (2 * (μ.1 + 1) + 6 * (μ.2 + 1)),
        mem_laurentSubring_zpow _ _⟩ +
      ⟨(g2RatParam : RatFunc ℂ) ^ (-(2 * (μ.1 + 1) + 6 * (μ.2 + 1))),
        mem_laurentSubring_zpow _ _⟩ +
      ⟨(g2RatParam : RatFunc ℂ) ^ (4 * (μ.1 + 1) + 6 * (μ.2 + 1)),
        mem_laurentSubring_zpow _ _⟩ +
      ⟨(g2RatParam : RatFunc ℂ) ^ (-(4 * (μ.1 + 1) + 6 * (μ.2 + 1))),
        mem_laurentSubring_zpow _ _⟩ +
      ⟨(g2RatParam : RatFunc ℂ) ^ (6 * (μ.2 + 1)), mem_laurentSubring_zpow _ _⟩ +
      ⟨(g2RatParam : RatFunc ℂ) ^ (-(6 * (μ.2 + 1))), mem_laurentSubring_zpow _ _⟩ +
      ⟨(g2RatParam : RatFunc ℂ) ^ (6 * (μ.1 + 1) + 6 * (μ.2 + 1)),
        mem_laurentSubring_zpow _ _⟩ +
      ⟨(g2RatParam : RatFunc ℂ) ^ (-(6 * (μ.1 + 1) + 6 * (μ.2 + 1))),
        mem_laurentSubring_zpow _ _⟩ +
      ⟨(g2RatParam : RatFunc ℂ) ^ (6 * (μ.1 + 1) + 12 * (μ.2 + 1)),
        mem_laurentSubring_zpow _ _⟩ +
      ⟨(g2RatParam : RatFunc ℂ) ^ (-(6 * (μ.1 + 1) + 12 * (μ.2 + 1))),
        mem_laurentSubring_zpow _ _⟩ := by
    apply Subtype.ext
    simp only [Subring.coe_add, Subring.coe_one, g2Char2_def]
    ring
  rw [h2, g2Char2_def]
  simp only [map_add, map_one, laurentSpec_zpow]
  ring

/-- **Generic Central Character Separation**: over `RatFunc ℂ`, the pair `(g2Char1, g2Char2)` is
injective on all dominant weights `ℕ × ℕ`. -/
theorem g2Char_pair_inj_rat {μ ν : ℕ × ℕ}
    (h1 : g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) =
      g2Char1 (g2RatParam : RatFunc ℂ) ((ν.1 : ℤ), (ν.2 : ℤ)))
    (h2 : g2Char2 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) =
      g2Char2 (g2RatParam : RatFunc ℂ) ((ν.1 : ℤ), (ν.2 : ℤ))) :
    μ = ν := by
  let k : ℕ := max (μ.1 + 2 * μ.2) (ν.1 + 2 * ν.2)
  have hc1 := congrArg (laurentSpec (g2RootOfUnityUnit k))
    (Subtype.ext h1 :
      (⟨g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)),
        g2Char1_mem_laurent _⟩ : laurentSubring g2RatParam) =
      ⟨g2Char1 (g2RatParam : RatFunc ℂ) ((ν.1 : ℤ), (ν.2 : ℤ)), g2Char1_mem_laurent _⟩)
  have hc2 := congrArg (laurentSpec (g2RootOfUnityUnit k))
    (Subtype.ext h2 :
      (⟨g2Char2 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)),
        g2Char2_mem_laurent _⟩ : laurentSubring g2RatParam) =
      ⟨g2Char2 (g2RatParam : RatFunc ℂ) ((ν.1 : ℤ), (ν.2 : ℤ)), g2Char2_mem_laurent _⟩)
  rw [laurentSpec_g2Char1, laurentSpec_g2Char1] at hc1
  rw [laurentSpec_g2Char2, laurentSpec_g2Char2] at hc2
  exact g2Char_pair_inj_on_closedAlcove k
    (le_trans (le_max_left _ _) (Nat.le_succ _))
    (le_trans (le_max_right _ _) (Nat.le_succ _)) hc1 hc2

/-! ### 2. Generic Submodules, Orthogonal Complements, and Orthogonal Projections -/

/-- A $U_v(\mathfrak{g}_2)$-submodule of the generic tensor power $P_n$ over `RatFunc ℂ`. -/
@[ext]
structure G2PowSubmod (n : ℕ) where
  /-- Underlying `RatFunc ℂ`-linear subspace of `g2FundPowIdx n → RatFunc ℂ`. -/
  toSubmodule : Submodule (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ)
  /-- Closure under all weight projections `g2WtProj n μ`. -/
  wt_mem : ∀ (μ : ℤ × ℤ) {x}, x ∈ toSubmodule → g2WtProj n μ x ∈ toSubmodule
  /-- Closure under simple raising operators `E_0, E_1`. -/
  actE_mem : ∀ (i : Fin 2) {x}, x ∈ toSubmodule → g2PowActE g2RatParam n i x ∈ toSubmodule
  /-- Closure under simple lowering operators `F_0, F_1`. -/
  actF_mem : ∀ (i : Fin 2) {x}, x ∈ toSubmodule → g2PowActF g2RatParam n i x ∈ toSubmodule

namespace G2PowSubmod

instance instG2U1 (n : ℕ) : PartialOrder (G2PowSubmod n) where
  le U V := U.toSubmodule ≤ V.toSubmodule
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := le_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := G2PowSubmod.ext (le_antisymm h₁ h₂)

lemma le_def {n : ℕ} {U V : G2PowSubmod n} :
    U ≤ V ↔ U.toSubmodule ≤ V.toSubmodule := Iff.rfl

/-- Zero submodule of $P_n$. -/
noncomputable def bot (n : ℕ) : G2PowSubmod n where
  toSubmodule := ⊥
  wt_mem _ _ hx := by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
  actE_mem _ _ hx := by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
  actF_mem _ _ hx := by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]

/-- Full module $P_n$ as a submodule. -/
noncomputable def top (n : ℕ) : G2PowSubmod n where
  toSubmodule := ⊤
  wt_mem _ _ _ := trivial
  actE_mem _ _ _ := trivial
  actF_mem _ _ _ := trivial

/-- Intersection of two submodules of $P_n$. -/
noncomputable def inf {n : ℕ} (U V : G2PowSubmod n) : G2PowSubmod n where
  toSubmodule := U.toSubmodule ⊓ V.toSubmodule
  wt_mem μ _ hx := ⟨U.wt_mem μ hx.1, V.wt_mem μ hx.2⟩
  actE_mem i _ hx := ⟨U.actE_mem i hx.1, V.actE_mem i hx.2⟩
  actF_mem i _ hx := ⟨U.actF_mem i hx.1, V.actF_mem i hx.2⟩

/-- Sum of two submodules of $P_n$. -/
noncomputable def sup {n : ℕ} (U V : G2PowSubmod n) : G2PowSubmod n where
  toSubmodule := U.toSubmodule ⊔ V.toSubmodule
  wt_mem μ _ hx := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (U.wt_mem μ hu) (V.wt_mem μ hv)
  actE_mem i _ hx := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (U.actE_mem i hu) (V.actE_mem i hv)
  actF_mem i _ hx := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (U.actF_mem i hu) (V.actF_mem i hv)

@[simp] lemma bot_toSubmodule (n : ℕ) : (bot n).toSubmodule = ⊥ := rfl

@[simp] lemma top_toSubmodule (n : ℕ) : (top n).toSubmodule = ⊤ := rfl

@[simp] lemma inf_toSubmodule {n : ℕ} (U V : G2PowSubmod n) :
    (U.inf V).toSubmodule = U.toSubmodule ⊓ V.toSubmodule := rfl

@[simp] lemma sup_toSubmodule {n : ℕ} (U V : G2PowSubmod n) :
    (U.sup V).toSubmodule = U.toSubmodule ⊔ V.toSubmodule := rfl

lemma wt_sum_eq (n : ℕ) (z : g2FundPowIdx n → RatFunc ℂ) :
    z = ∑ ν ∈ Finset.univ.image (g2PowWt (n := n)), g2WtProj n ν z := by
  funext p
  rw [Finset.sum_apply, Finset.sum_eq_single (g2PowWt p)]
  · simp
  · intro ν _ hν; simp [Ne.symm hν]
  · intro hm; exact (hm (Finset.mem_image_of_mem _ (Finset.mem_univ p))).elim

lemma g2WtProj_eq_self_of_wt {n : ℕ} {μ : ℤ × ℤ} {x : g2FundPowIdx n → RatFunc ℂ}
    (hx : ∀ p, x p ≠ 0 → g2PowWt p = μ) : g2WtProj n μ x = x := by
  funext p
  by_cases hp : x p = 0
  · simp [hp]
  · simp [hx p hp]

lemma g2WtProj_eq_zero_of_wt_ne {n : ℕ} {μ ν : ℤ × ℤ} {x : g2FundPowIdx n → RatFunc ℂ}
    (hx : ∀ p, x p ≠ 0 → g2PowWt p = ν) (hne : ν ≠ μ) : g2WtProj n μ x = 0 := by
  funext p
  by_cases hp : x p = 0
  · simp [hp]
  · have : g2PowWt p ≠ μ := by rw [hx p hp]; exact hne
    simp [this]

/-- Construct a `G2LusModHom` over `RatFunc ℂ` from a linear map commuting with weight projections
and simple generators `E_i, F_i`. -/
noncomputable def g2ModHomOfComm {n₁ n₂ : ℕ}
    (L : (g2FundPowIdx n₁ → RatFunc ℂ) →ₗ[RatFunc ℂ]
      (g2FundPowIdx n₂ → RatFunc ℂ))
    (hwt : ∀ ν, L ∘ₗ g2WtProj n₁ ν = g2WtProj n₂ ν ∘ₗ L)
    (hE : ∀ i, L ∘ₗ g2PowActE g2RatParam n₁ i = g2PowActE g2RatParam n₂ i ∘ₗ L)
    (hF : ∀ i, L ∘ₗ g2PowActF g2RatParam n₁ i = g2PowActF g2RatParam n₂ i ∘ₗ L) :
    G2LusModHom g2RatParam n₁ n₂ :=
  G2LusModHom.ofRatModHom
    { toFun := L
      map_wt := fun a b h ↦ by
        let a' : g2FundPowIdx n₁ := a
        let b' : g2FundPowIdx n₂ := b
        have ha : g2WtProj n₁ (g2PowWt a') (Pi.single a' (1 : RatFunc ℂ)) = Pi.single a' 1 :=
          g2WtProj_eq_self_of_wt fun c hc ↦ by
            by_cases hca : c = a'
            · exact hca ▸ rfl
            · exact (hc (Pi.single_eq_of_ne hca 1)).elim
        have heq := congrFun (congrArg (fun M ↦ M (Pi.single a' 1)) (hwt (g2PowWt a'))) b'
        change L (g2WtProj n₁ (g2PowWt a') (Pi.single a' 1)) b' =
          g2WtProj n₂ (g2PowWt a') (L (Pi.single a' 1)) b' at heq
        rw [ha, g2WtProj_apply] at heq
        by_contra hne
        have hne' : g2PowWt b' ≠ g2PowWt a' := hne
        simp only [hne', ↓reduceIte] at heq
        exact h heq
      map_E := hE
      map_F := hF }

@[simp] lemma g2ModHomOfComm_toFun {n₁ n₂ : ℕ}
    (L : (g2FundPowIdx n₁ → RatFunc ℂ) →ₗ[RatFunc ℂ]
      (g2FundPowIdx n₂ → RatFunc ℂ))
    (hwt : ∀ ν, L ∘ₗ g2WtProj n₁ ν = g2WtProj n₂ ν ∘ₗ L)
    (hE : ∀ i, L ∘ₗ g2PowActE g2RatParam n₁ i = g2PowActE g2RatParam n₂ i ∘ₗ L)
    (hF : ∀ i, L ∘ₗ g2PowActF g2RatParam n₁ i = g2PowActF g2RatParam n₂ i ∘ₗ L) :
    (g2ModHomOfComm L hwt hE hF).toFun = L :=
  G2LusModHom.ofRatModHom_toFun _

lemma diag_mem {n : ℕ} (U : G2PowSubmod n) (c : ℤ × ℤ → RatFunc ℂ)
    {z : g2FundPowIdx n → RatFunc ℂ} (hz : z ∈ U.toSubmodule) :
    diagEnd (fun p ↦ c (g2PowWt p)) z ∈ U.toSubmodule := by
  have hdecomp : diagEnd (fun p ↦ c (g2PowWt p)) z =
      ∑ ν ∈ Finset.univ.image (g2PowWt (n := n)), c ν • g2WtProj n ν z := by
    conv_lhs => rw [wt_sum_eq n z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    funext p
    simp only [diagEnd_apply, g2WtProj_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hp : g2PowWt p = ν <;> simp [hp]
  rw [hdecomp]
  exact U.toSubmodule.sum_mem fun ν _ ↦ U.toSubmodule.smul_mem (c ν) (U.wt_mem ν hz)

private lemma powFormK_conj {n : ℕ} (x y : g2FundPowIdx n → RatFunc ℂ) :
    conjRatFunc (powFormK x y) = powFormK y x := by
  change conjRatFunc (∑ p : g2FundPowIdx n, g2PowFormWt g2RatParam p * conjRatFunc (x p) * y p) =
    ∑ p : g2FundPowIdx n, g2PowFormWt g2RatParam p * conjRatFunc (y p) * x p
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_mul, map_mul, conjRatFunc_g2PowFormWt, conjRatFunc_invol]
  ring

lemma powFormK_eq_zero_comm {n : ℕ} {x y : g2FundPowIdx n → RatFunc ℂ} :
    powFormK x y = 0 ↔ powFormK y x = 0 := by
  constructor <;> intro h
  · rw [← powFormK_conj, h, map_zero]
  · rw [← powFormK_conj, h, map_zero]

/-- Contravariant orthogonal complement $U^\perp$ of a submodule $U \le P_n$. -/
noncomputable def orth {n : ℕ} (U : G2PowSubmod n) : G2PowSubmod n where
  toSubmodule := powFormKOrth U.toSubmodule
  wt_mem μ _ hw z hz := by
    rw [powFormK_wtProj_adj]; exact hw _ (U.wt_mem μ hz)
  actE_mem i _ hw z hz := by
    rw [powFormK_actE_adj]
    exact hw _ (U.toSubmodule.smul_mem _ (U.actF_mem i
      (U.diag_mem (fun ν ↦ (g2RatParam : RatFunc ℂ) ^ g2WeightForm3 ν (g2SimpleRoot i)) hz)))
  actF_mem i _ hw z hz := by
    rw [powFormK_actF_adj]
    exact hw _ (U.toSubmodule.smul_mem _ (U.diag_mem
      (fun ν ↦ (g2RatParam : RatFunc ℂ) ^ (-g2WeightForm3 ν (g2SimpleRoot i)))
      (U.actE_mem i hz)))

lemma isCompl_orth {n : ℕ} (U : G2PowSubmod n) : IsCompl U.toSubmodule U.orth.toSubmodule :=
  powFormK_isCompl_orth U.toSubmodule

lemma orth_antitone {n : ℕ} {U V : G2PowSubmod n} (h : U ≤ V) : V.orth ≤ U.orth :=
  fun _ hw x hx ↦ hw x (h hx)

lemma le_orth_comm {n : ℕ} {U V : G2PowSubmod n} : U ≤ V.orth ↔ V ≤ U.orth := by
  constructor <;> intro h x hx y hy
  · exact powFormK_eq_zero_comm.mp (h hy x hx)
  · exact powFormK_eq_zero_comm.mp (h hy x hx)

/-- Underlying linear endomorphism of the orthogonal projection onto `U` along `U.orth`. -/
noncomputable def projLin {n : ℕ} (U : G2PowSubmod n) :
    Module.End (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ) :=
  U.toSubmodule.subtype ∘ₗ Submodule.projectionOnto U.toSubmodule U.orth.toSubmodule
    U.isCompl_orth

lemma projLin_apply_mem {n : ℕ} (U : G2PowSubmod n) {x : g2FundPowIdx n → RatFunc ℂ}
    (hx : x ∈ U.toSubmodule) : U.projLin x = x :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_left U.isCompl_orth ⟨x, hx⟩)

lemma projLin_apply_orth {n : ℕ} (U : G2PowSubmod n) {x : g2FundPowIdx n → RatFunc ℂ}
    (hx : x ∈ U.orth.toSubmodule) : U.projLin x = 0 := by
  dsimp only [projLin, LinearMap.comp_apply, Submodule.coe_subtype]
  rw [Submodule.projectionOnto_apply_right U.isCompl_orth ⟨x, hx⟩]; rfl

lemma projLin_comm {n : ℕ} (U : G2PowSubmod n)
    (L : Module.End (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ))
    (hLU : ∀ {x}, x ∈ U.toSubmodule → L x ∈ U.toSubmodule)
    (hLO : ∀ {x}, x ∈ U.orth.toSubmodule → L x ∈ U.orth.toSubmodule) :
    U.projLin ∘ₗ L = L ∘ₗ U.projLin := by
  refine LinearMap.ext fun x ↦ ?_
  have hsplit : x ∈ U.toSubmodule ⊔ U.orth.toSubmodule := by
    rw [U.isCompl_orth.codisjoint.eq_top]; trivial
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hsplit
  simp only [LinearMap.comp_apply, map_add, map_zero, U.projLin_apply_mem hu,
    U.projLin_apply_orth hw, add_zero, U.projLin_apply_mem (hLU hu),
    U.projLin_apply_orth (hLO hw)]

/-- Orthogonal projection $p_U : P_n \to P_n$ onto `U` along `U.orth`, as a `G2LusModHom`. -/
noncomputable def proj {n : ℕ} (U : G2PowSubmod n) : G2LusModHom g2RatParam n n :=
  g2ModHomOfComm U.projLin
    (fun ν ↦ U.projLin_comm _ (U.wt_mem ν) (U.orth.wt_mem ν))
    (fun i ↦ U.projLin_comm _ (U.actE_mem i) (U.orth.actE_mem i))
    (fun i ↦ U.projLin_comm _ (U.actF_mem i) (U.orth.actF_mem i))

@[simp] lemma proj_toFun {n : ℕ} (U : G2PowSubmod n) : U.proj.toFun = U.projLin :=
  g2ModHomOfComm_toFun _ _ _ _

lemma proj_mem {n : ℕ} (U : G2PowSubmod n) (x : g2FundPowIdx n → RatFunc ℂ) :
    U.proj.toFun x ∈ U.toSubmodule := by
  rw [proj_toFun]
  exact (Submodule.projectionOnto U.toSubmodule U.orth.toSubmodule U.isCompl_orth x).2

lemma proj_apply_mem {n : ℕ} (U : G2PowSubmod n) {x : g2FundPowIdx n → RatFunc ℂ}
    (hx : x ∈ U.toSubmodule) : U.proj.toFun x = x := by
  rw [proj_toFun]; exact U.projLin_apply_mem hx

lemma proj_apply_orth {n : ℕ} (U : G2PowSubmod n) {x : g2FundPowIdx n → RatFunc ℂ}
    (hx : x ∈ U.orth.toSubmodule) : U.proj.toFun x = 0 := by
  rw [proj_toFun]; exact U.projLin_apply_orth hx

lemma sub_proj_mem_orth {n : ℕ} (U : G2PowSubmod n) (x : g2FundPowIdx n → RatFunc ℂ) :
    x - U.proj.toFun x ∈ U.orth.toSubmodule := by
  have hsplit : x ∈ U.toSubmodule ⊔ U.orth.toSubmodule := by
    rw [U.isCompl_orth.codisjoint.eq_top]; trivial
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hsplit
  rw [map_add, U.proj_apply_mem hu, U.proj_apply_orth hw, add_zero, add_sub_cancel_left]
  exact hw

@[simp] lemma proj_comp_proj {n : ℕ} (U : G2PowSubmod n) :
    U.proj.comp U.proj = U.proj := by
  apply G2LusModHom.ext; refine LinearMap.ext fun x ↦ ?_
  rw [G2LusModHom.comp_toFun, LinearMap.comp_apply, U.proj_apply_mem (U.proj_mem x)]

lemma proj_comp_of_le_orth {n : ℕ} {U V : G2PowSubmod n} (h : U ≤ V.orth) :
    V.proj.comp U.proj = 0 := by
  apply G2LusModHom.ext; refine LinearMap.ext fun x ↦ ?_
  rw [G2LusModHom.comp_toFun, G2LusModHom.zero_toFun, LinearMap.comp_apply, LinearMap.zero_apply]
  exact V.proj_apply_orth (h (U.proj_mem x))

lemma proj_top (n : ℕ) : (top n).proj = G2LusModHom.id g2RatParam n := by
  apply G2LusModHom.ext; refine LinearMap.ext fun x ↦ ?_
  exact (top n).proj_apply_mem trivial

lemma proj_bot (n : ℕ) : (bot n).proj = 0 := by
  apply G2LusModHom.ext; refine LinearMap.ext fun x ↦ ?_
  have h := (bot n).proj_mem x
  rw [bot_toSubmodule, Submodule.mem_bot] at h
  exact h

lemma proj_split_le {n : ℕ} {U V : G2PowSubmod n} (hVU : V ≤ U) :
    U.proj = V.proj + (U.inf V.orth).proj := by
  apply G2LusModHom.ext; refine LinearMap.ext fun x ↦ ?_
  have hsplit1 : x ∈ U.toSubmodule ⊔ U.orth.toSubmodule := by
    rw [U.isCompl_orth.codisjoint.eq_top]; trivial
  obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hsplit1
  have hsplit2 : u ∈ V.toSubmodule ⊔ V.orth.toSubmodule := by
    rw [V.isCompl_orth.codisjoint.eq_top]; trivial
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hsplit2
  have hwU : w ∈ U.toSubmodule := by
    have : w = (v + w) - v := by abel
    rw [this]; exact U.toSubmodule.sub_mem hu (hVU hv)
  have hwUV : w ∈ (U.inf V.orth).toSubmodule := ⟨hwU, hw⟩
  have hv_orth : v ∈ (U.inf V.orth).orth.toSubmodule := fun y hy ↦
    powFormK_eq_zero_comm.mp (hy.2 v hv)
  have hz_V : z ∈ V.orth.toSubmodule := orth_antitone hVU hz
  have hz_UV : z ∈ (U.inf V.orth).orth.toSubmodule :=
    orth_antitone (show U.inf V.orth ≤ U from fun _ h ↦ h.1) hz
  simp only [G2LusModHom.add_toFun, LinearMap.add_apply, map_add, U.proj_apply_mem hu,
    U.proj_apply_orth hz, V.proj_apply_mem hv, V.proj_apply_orth hw, V.proj_apply_orth hz_V,
    (U.inf V.orth).proj_apply_mem hwUV, (U.inf V.orth).proj_apply_orth hv_orth,
    (U.inf V.orth).proj_apply_orth hz_UV, add_zero, zero_add]

/-- Kernel of a generic Lusztig morphism as a `G2PowSubmod`. -/
noncomputable def kerSubmod {m n : ℕ} (f : G2LusModHom g2RatParam m n) : G2PowSubmod m where
  toSubmodule := LinearMap.ker f.toFun
  wt_mem μ x hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    have h := congrArg (fun L ↦ L x) (f.map_wtProj μ)
    simp only [LinearMap.comp_apply, hx, map_zero] at h
    exact h
  actE_mem i x hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    have h := congrArg (fun L ↦ L x) (f.map_divPowE i 1)
    simp only [LinearMap.comp_apply, divPowE_one, hx, map_zero] at h
    exact h
  actF_mem i x hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    have h := congrArg (fun L ↦ L x) (f.map_divPowF i 1)
    simp only [LinearMap.comp_apply, divPowF_one, hx, map_zero] at h
    exact h

/-- Image of a `G2PowSubmod` under a generic Lusztig morphism. -/
noncomputable def mapSubmod {m n : ℕ} (f : G2LusModHom g2RatParam m n) (U : G2PowSubmod m) :
    G2PowSubmod n where
  toSubmodule := U.toSubmodule.map f.toFun
  wt_mem μ y hy := by
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    have h := congrArg (fun L ↦ L x) (f.map_wtProj μ)
    simp only [LinearMap.comp_apply] at h
    rw [← h]
    exact Submodule.mem_map_of_mem (U.wt_mem μ hx)
  actE_mem i y hy := by
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    have h := congrArg (fun L ↦ L x) (f.map_divPowE i 1)
    simp only [LinearMap.comp_apply, divPowE_one] at h
    rw [← h]
    exact Submodule.mem_map_of_mem (U.actE_mem i hx)
  actF_mem i y hy := by
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    have h := congrArg (fun L ↦ L x) (f.map_divPowF i 1)
    simp only [LinearMap.comp_apply, divPowF_one] at h
    rw [← h]
    exact Submodule.mem_map_of_mem (U.actF_mem i hx)

/-- Isotypic component of `U` for dominant weight `μ : ℕ × ℕ`, defined as the joint
`(g2Char1PowHom, g2Char2PowHom)`-eigenspace in `U`. -/
noncomputable def isotypic {n : ℕ} (U : G2PowSubmod n) (μ : ℕ × ℕ) : G2PowSubmod n :=
  (U.inf (kerSubmod (g2Char1PowHom n -
    g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) •
      G2LusModHom.id g2RatParam n))).inf
  (kerSubmod (g2Char2PowHom n -
    g2Char2 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) •
      G2LusModHom.id g2RatParam n))

/-! ### 3. Singular Vectors, Lowering Span, and Irreducible Submodules -/

/-- Every nonzero submodule of $P_n$ contains a nonzero singular vector of dominant weight. -/
theorem exists_sing_of_ne_bot {n : ℕ} (U : G2PowSubmod n) (hU : U.toSubmodule ≠ ⊥) :
    ∃ (μ : ℕ × ℕ) (x : g2FundPowIdx n → RatFunc ℂ),
      x ∈ U.toSubmodule ∧ x ≠ 0 ∧ IsPowSing n ((μ.1 : ℤ), (μ.2 : ℤ)) x := by
  classical
  have hex : ∃ w ∈ U.toSubmodule, w ≠ 0 := by
    by_contra hall; push Not at hall
    exact hU ((Submodule.eq_bot_iff U.toSubmodule).mpr hall)
  obtain ⟨w, hwU, hw0⟩ := hex
  let wts : Finset (ℤ × ℤ) :=
    (Finset.univ.image (g2PowWt (n := n))).filter fun ν ↦
      ∃ u ∈ U.toSubmodule, u ≠ 0 ∧ g2WtProj n ν u = u
  have hwts_ne : wts.Nonempty := by
    have hne_sum : ∑ ν ∈ Finset.univ.image (g2PowWt (n := n)), g2WtProj n ν w ≠ 0 := by
      rwa [← wt_sum_eq n w]
    have ⟨ν, hν, hν0⟩ :
        ∃ ν ∈ Finset.univ.image (g2PowWt (n := n)), g2WtProj n ν w ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne_sum (Finset.sum_eq_zero hall)
    refine ⟨ν, Finset.mem_filter.mpr ⟨hν, g2WtProj n ν w, U.wt_mem ν hwU, hν0, ?_⟩⟩
    funext p; by_cases hp : g2PowWt p = ν <;> simp [hp]
  obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ := Finset.exists_max_image wts g2Height hwts_ne
  obtain ⟨_, x, hxU, hx0, hx_proj⟩ := Finset.mem_filter.mp hμ₀_mem
  have hx_wt : ∀ p, x p ≠ 0 → g2PowWt p = μ₀ := by
    intro p hp
    have h1 := congrFun hx_proj p
    rw [g2WtProj_apply] at h1
    by_contra hne_p
    simp only [hne_p, ↓reduceIte] at h1
    exact hp h1.symm
  have hxE : ∀ i : Fin 2, g2PowActE g2RatParam n i x = 0 := by
    intro i
    by_contra hEx0
    have hEx_wt : ∀ p, g2PowActE g2RatParam n i x p ≠ 0 →
        g2PowWt p = μ₀ + g2SimpleRoot i := by
      intro p hp
      have hexp : x = ∑ b : g2FundPowIdx n, x b • Pi.single b 1 := by
        funext b; simp [Pi.single_apply]
      rw [hexp, map_sum, Finset.sum_apply] at hp
      obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      rw [map_smul, Pi.smul_apply, smul_eq_mul] at hb
      have h1 := divPowE_wt g2RatParam i n 1 p b
        (by simpa [divPowE_one] using right_ne_zero_of_mul hb)
      rw [Nat.cast_one, one_smul, hx_wt b (left_ne_zero_of_mul hb)] at h1
      exact h1
    obtain ⟨p₀, hp₀⟩ : ∃ p₀, g2PowActE g2RatParam n i x p₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hEx0 (funext hall)
    have hmem_img : μ₀ + g2SimpleRoot i ∈ Finset.univ.image (g2PowWt (n := n)) :=
      Finset.mem_image.mpr ⟨p₀, Finset.mem_univ p₀, hEx_wt p₀ hp₀⟩
    have hmem_wts : μ₀ + g2SimpleRoot i ∈ wts := by
      refine Finset.mem_filter.mpr
        ⟨hmem_img, g2PowActE g2RatParam n i x, U.actE_mem i hxU, hEx0, ?_⟩
      funext p; rw [g2WtProj_apply]
      by_cases hp : g2PowActE g2RatParam n i x p = 0
      · simp [hp]
      · rw [hEx_wt p hp]; simp
    have hle := hμ₀_max (μ₀ + g2SimpleRoot i) hmem_wts
    rw [g2Height_add] at hle
    have hpos : 0 < g2Height (g2SimpleRoot i) := by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, g2SimpleRoot_zero, g2SimpleRoot_one, g2Height_eq] <;>
        norm_num
    omega
  have h0 : 0 ≤ μ₀.1 := by
    have := pow_ihw_wt_nonneg hx0 hx_wt (hxE 0)
    rwa [g2WtCoord_zero] at this
  have h1 : 0 ≤ μ₀.2 := by
    have := pow_ihw_wt_nonneg hx0 hx_wt (hxE 1)
    rwa [g2WtCoord_one] at this
  refine ⟨(μ₀.1.toNat, μ₀.2.toNat), x, hxU, hx0, ?_, hxE⟩
  intro p hp
  rw [hx_wt p hp]
  exact Prod.ext (Int.toNat_of_nonneg h0).symm (Int.toNat_of_nonneg h1).symm

/-- Weight drop of a lowering word `w : List (Fin 2)`. -/
def g2WordWeight : List (Fin 2) → ℤ × ℤ
  | [] => (0, 0)
  | i :: w => g2SimpleRoot i + g2WordWeight w

lemma g2WordWeight_height_nonneg (w : List (Fin 2)) : 0 ≤ g2Height (g2WordWeight w) := by
  induction w with
  | nil => rw [g2WordWeight, g2Height_eq]; norm_num
  | cons i w ih =>
    rw [g2WordWeight, g2Height_add]
    have hpos : 0 < g2Height (g2SimpleRoot i) := by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, g2SimpleRoot_zero, g2SimpleRoot_one, g2Height_eq] <;>
        norm_num
    omega

lemma g2WordWeight_height_pos {w : List (Fin 2)} (hw : w ≠ []) :
    0 < g2Height (g2WordWeight w) := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons i w =>
    rw [g2WordWeight, g2Height_add]
    have hpos : 0 < g2Height (g2SimpleRoot i) := by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, g2SimpleRoot_zero, g2SimpleRoot_one, g2Height_eq] <;>
        norm_num
    have hnn := g2WordWeight_height_nonneg w
    omega

lemma g2WordWeight_len_nonneg (w : List (Fin 2)) : 0 ≤ g2Len (g2WordWeight w) := by
  induction w with
  | nil => rw [g2WordWeight, g2Len_zero]
  | cons i w ih =>
    rw [g2WordWeight, g2Len_add]
    have hnn : 0 ≤ g2Len (g2SimpleRoot i) := by
      fin_cases i <;> simp [g2Len]
    omega

lemma evalWordF_wt {n : ℕ} {μ : ℤ × ℤ} {x : g2FundPowIdx n → RatFunc ℂ}
    (hxw : ∀ p, x p ≠ 0 → g2PowWt p = μ) (w : List (Fin 2)) :
    ∀ p, evalWordList (g2PowActF g2RatParam n) w x p ≠ 0 →
      g2PowWt p = μ - g2WordWeight w := by
  induction w with
  | nil =>
    intro p hp
    rw [evalWordList_nil, LinearMap.id_apply] at hp
    rw [hxw p hp, g2WordWeight]
    exact Prod.ext (sub_zero _).symm (sub_zero _).symm
  | cons i w ih =>
    intro p hp
    rw [evalWordList_cons, LinearMap.comp_apply] at hp
    set y := evalWordList (g2PowActF g2RatParam n) w x
    have hexp : y = ∑ b : g2FundPowIdx n, y b • Pi.single b 1 := by
      funext b; simp [Pi.single_apply]
    rw [hexp, map_sum, Finset.sum_apply] at hp
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at hb
    have h1 := divPowF_wt g2RatParam i n 1 p b
      (by simpa [divPowF_one] using right_ne_zero_of_mul hb)
    rw [Nat.cast_one, one_smul, ih b (left_ne_zero_of_mul hb)] at h1
    rw [h1, g2WordWeight]
    abel

/-- Submodule generated by all lowering words `F_w x` applied to a singular vector `x`. -/
noncomputable def lowerSpanSubmod {n : ℕ} {μ : ℤ × ℤ} {x : g2FundPowIdx n → RatFunc ℂ}
    (hx : IsPowSing n μ x) : G2PowSubmod n := by
  let S : Submodule (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ) :=
    Submodule.span (RatFunc ℂ)
      (Set.range fun w : List (Fin 2) ↦ evalWordList (g2PowActF g2RatParam n) w x)
  have hwt : ∀ (ν : ℤ × ℤ) {z}, z ∈ S → g2WtProj n ν z ∈ S := by
    intro ν z hz
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact S.zero_mem)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact S.add_mem hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact S.smul_mem c hu) hz
    rintro y ⟨w, rfl⟩
    by_cases hμ : μ - g2WordWeight w = ν
    · rw [g2WtProj_eq_self_of_wt (fun p hp ↦ (evalWordF_wt hx.1 w p hp).trans hμ)]
      exact Submodule.subset_span ⟨w, rfl⟩
    · rw [g2WtProj_eq_zero_of_wt_ne (evalWordF_wt hx.1 w) hμ]
      exact S.zero_mem
  have hdiag : ∀ (c : ℤ × ℤ → RatFunc ℂ) {z}, z ∈ S →
      diagEnd (fun p ↦ c (g2PowWt p)) z ∈ S := by
    intro c z hz
    have hdecomp : diagEnd (fun p ↦ c (g2PowWt p)) z =
        ∑ ν ∈ Finset.univ.image (g2PowWt (n := n)), c ν • g2WtProj n ν z := by
      conv_lhs => rw [wt_sum_eq n z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      funext p
      simp only [diagEnd_apply, g2WtProj_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hp : g2PowWt p = ν <;> simp [hp]
    rw [hdecomp]
    exact S.sum_mem fun ν _ ↦ S.smul_mem (c ν) (hwt ν hz)
  have hF : ∀ (i : Fin 2) {z}, z ∈ S → g2PowActF g2RatParam n i z ∈ S := by
    intro i z hz
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact S.zero_mem)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact S.add_mem hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact S.smul_mem c hu) hz
    rintro y ⟨w, rfl⟩
    exact Submodule.subset_span ⟨i :: w, rfl⟩
  have hE : ∀ (i : Fin 2) {z}, z ∈ S → g2PowActE g2RatParam n i z ∈ S := by
    intro i z hz
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact S.zero_mem)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact S.add_mem hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact S.smul_mem c hu) hz
    rintro y ⟨w, rfl⟩
    induction w with
    | nil =>
      dsimp only
      rw [evalWordList_nil, LinearMap.id_apply, hx.2 i]
      exact S.zero_mem
    | cons j w ih =>
      dsimp only
      rw [evalWordList_cons, LinearMap.comp_apply]
      set u := evalWordList (g2PowActF g2RatParam n) w x
      have huS : u ∈ S := Submodule.subset_span ⟨w, rfl⟩
      have hcomm := congrArg (fun L ↦ L u)
        ((g2Pow_spec g2RatParam_valid g2RatParam_sq_add_one_ne_zero n).2.2.1 i j)
      change g2PowActE g2RatParam n i (g2PowActF g2RatParam n j u) -
          g2PowActF g2RatParam n j (g2PowActE g2RatParam n i u) = _ at hcomm
      rw [eq_add_of_sub_eq' hcomm]
      refine S.add_mem (hF j ih) ?_
      split_ifs
      · rw [LinearMap.smul_apply, LinearMap.sub_apply]
        exact S.smul_mem _ (S.sub_mem
          (hdiag (fun ν ↦ (g2RatParam : RatFunc ℂ) ^ g2WeightForm3 ν (g2SimpleRoot i)) huS)
          (hdiag (fun ν ↦
            (g2RatParam : RatFunc ℂ) ^ (-g2WeightForm3 ν (g2SimpleRoot i))) huS))
      · rw [LinearMap.zero_apply]; exact S.zero_mem
  exact ⟨S, hwt, hE, hF⟩

lemma lowerSpanSubmod_le {n : ℕ} {μ : ℤ × ℤ} {x : g2FundPowIdx n → RatFunc ℂ}
    (hx : IsPowSing n μ x) {U : G2PowSubmod n} (hxU : x ∈ U.toSubmodule) :
    lowerSpanSubmod hx ≤ U := by
  change Submodule.span (RatFunc ℂ) _ ≤ U.toSubmodule
  rw [Submodule.span_le]
  rintro y ⟨w, rfl⟩
  induction w with
  | nil => simpa using hxU
  | cons i w ih => exact U.actF_mem i ih

lemma mem_lowerSpanSubmod_self {n : ℕ} {μ : ℤ × ℤ} {x : g2FundPowIdx n → RatFunc ℂ}
    (hx : IsPowSing n μ x) : x ∈ (lowerSpanSubmod hx).toSubmodule :=
  Submodule.subset_span ⟨[], by simp⟩

lemma lowerSpanSubmod_wt_bounds {n : ℕ} {μ : ℤ × ℤ} {x : g2FundPowIdx n → RatFunc ℂ}
    (hx : IsPowSing n μ x) {y : g2FundPowIdx n → RatFunc ℂ}
    (hy : y ∈ (lowerSpanSubmod hx).toSubmodule) (p : g2FundPowIdx n) (hp : y p ≠ 0) :
    g2Height (g2PowWt p) ≤ g2Height μ ∧
      (g2Height (g2PowWt p) = g2Height μ → g2PowWt p = μ) ∧
      g2Len (g2PowWt p) ≤ g2Len μ := by
  revert hp
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv huv ↦ by
      rw [Pi.add_apply] at huv
      by_cases hu0 : u p = 0
      · rw [hu0, zero_add] at huv; exact hv huv
      · exact hu hu0)
    (fun c u _ hu hcu ↦ hu (right_ne_zero_of_mul hcu)) hy
  rintro _ ⟨w, rfl⟩ hp
  rw [evalWordF_wt hx.1 w p hp, g2Height_sub, g2Len_sub]
  have hh := g2WordWeight_height_nonneg w
  have hl := g2WordWeight_len_nonneg w
  refine ⟨by omega, fun heq ↦ ?_, by omega⟩
  have hnil : w = [] := by
    by_contra hne
    have hpos := g2WordWeight_height_pos hne
    omega
  subst hnil; rw [g2WordWeight]; exact Prod.ext (sub_zero _) (sub_zero _)

lemma lowerSpanSubmod_hw_span {n : ℕ} {μ : ℤ × ℤ} {x : g2FundPowIdx n → RatFunc ℂ}
    (hx : IsPowSing n μ x) {y : g2FundPowIdx n → RatFunc ℂ}
    (hy : y ∈ (lowerSpanSubmod hx).toSubmodule) (hyw : ∀ p, y p ≠ 0 → g2PowWt p = μ) :
    ∃ c : RatFunc ℂ, y = c • x := by
  have hproj : ∀ z ∈ (lowerSpanSubmod hx).toSubmodule,
      ∃ c : RatFunc ℂ, g2WtProj n μ z = c • x := by
    intro z hz
    refine Submodule.span_induction ?_ ⟨0, by simp⟩
      (fun u v _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦
        ⟨c₁ + c₂, by rw [map_add, h₁, h₂, add_smul]⟩)
      (fun a u _ ⟨c, hc⟩ ↦ ⟨a * c, by rw [map_smul, hc, mul_smul]⟩) hz
    rintro _ ⟨w, rfl⟩
    cases w with
    | nil =>
      refine ⟨1, ?_⟩
      dsimp only
      rw [evalWordList_nil, LinearMap.id_apply, one_smul]
      exact g2WtProj_eq_self_of_wt hx.1
    | cons i w =>
      refine ⟨0, ?_⟩
      dsimp only
      rw [zero_smul]
      have hne : μ - g2WordWeight (i :: w) ≠ μ := by
        intro heq
        have hpos := g2WordWeight_height_pos (List.cons_ne_nil i w)
        have := congrArg g2Height heq
        rw [g2Height_sub] at this; omega
      exact g2WtProj_eq_zero_of_wt_ne (evalWordF_wt hx.1 (i :: w)) hne
  obtain ⟨c, hc⟩ := hproj y hy
  refine ⟨c, ?_⟩
  rw [← hc]
  exact (g2WtProj_eq_self_of_wt hyw).symm

/-- Irreducibility of a `G2PowSubmod`. -/
def IsIrredSubmod {n : ℕ} (U : G2PowSubmod n) : Prop :=
  U.toSubmodule ≠ ⊥ ∧ ∀ V : G2PowSubmod n, V ≤ U → V.toSubmodule = ⊥ ∨ V = U

/-- `IsHWIrred n μ U` states that `U` is an irreducible submodule of $P_n$ containing a nonzero
singular vector of dominant weight `μ : ℕ × ℕ`. -/
def IsHWIrred (n : ℕ) (μ : ℕ × ℕ) (U : G2PowSubmod n) : Prop :=
  IsIrredSubmod U ∧
    ∃ x ∈ U.toSubmodule, x ≠ 0 ∧ IsPowSing n ((μ.1 : ℤ), (μ.2 : ℤ)) x

lemma isHWIrred_eq_lowerSpan {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n}
    (hU : IsHWIrred n μ U) {x : g2FundPowIdx n → RatFunc ℂ}
    (hxU : x ∈ U.toSubmodule) (hx0 : x ≠ 0) (hx : IsPowSing n ((μ.1 : ℤ), (μ.2 : ℤ)) x) :
    lowerSpanSubmod hx = U := by
  have hle := lowerSpanSubmod_le hx hxU
  rcases hU.1.2 (lowerSpanSubmod hx) hle with hbot | heq
  · exfalso
    have hmem := mem_lowerSpanSubmod_self hx
    rw [hbot, Submodule.mem_bot] at hmem
    exact hx0 hmem
  · exact heq

lemma isHWIrred_char1 {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n} (hU : IsHWIrred n μ U)
    {u : g2FundPowIdx n → RatFunc ℂ} (hu : u ∈ U.toSubmodule) :
    (g2Char1PowHom n).toFun u =
      g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • u := by
  obtain ⟨hIrr, x, hxU, hx0, hxSing⟩ := hU
  let K₁ := U.inf (kerSubmod (g2Char1PowHom n -
    g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) •
      G2LusModHom.id g2RatParam n))
  have hxK : x ∈ K₁.toSubmodule := by
    refine ⟨hxU, ?_⟩
    change (g2Char1PowHom n).toFun x -
      g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • x = 0
    rw [g2Char1PowHom_singular hxSing, sub_self]
  have hKeq : K₁ = U := by
    rcases hIrr.2 K₁ (fun _ h ↦ h.1) with hbot | heq
    · exfalso; rw [hbot, Submodule.mem_bot] at hxK; exact hx0 hxK
    · exact heq
  have huK : u ∈ K₁.toSubmodule := by rw [hKeq]; exact hu
  have h0 : (g2Char1PowHom n).toFun u -
      g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • u = 0 := huK.2
  exact sub_eq_zero.mp h0

lemma isHWIrred_char2 {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n} (hU : IsHWIrred n μ U)
    {u : g2FundPowIdx n → RatFunc ℂ} (hu : u ∈ U.toSubmodule) :
    (g2Char2PowHom n).toFun u =
      g2Char2 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • u := by
  obtain ⟨hIrr, x, hxU, hx0, hxSing⟩ := hU
  let K₂ := U.inf (kerSubmod (g2Char2PowHom n -
    g2Char2 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) •
      G2LusModHom.id g2RatParam n))
  have hxK : x ∈ K₂.toSubmodule := by
    refine ⟨hxU, ?_⟩
    change (g2Char2PowHom n).toFun x -
      g2Char2 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • x = 0
    rw [g2Char2PowHom_singular hxSing, sub_self]
  have hKeq : K₂ = U := by
    rcases hIrr.2 K₂ (fun _ h ↦ h.1) with hbot | heq
    · exfalso; rw [hbot, Submodule.mem_bot] at hxK; exact hx0 hxK
    · exact heq
  have huK : u ∈ K₂.toSubmodule := by rw [hKeq]; exact hu
  have h0 : (g2Char2PowHom n).toFun u -
      g2Char2 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • u = 0 := huK.2
  exact sub_eq_zero.mp h0

lemma isHWIrred_sing_wt {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n} (hU : IsHWIrred n μ U)
    {ν : ℤ × ℤ} {y : g2FundPowIdx n → RatFunc ℂ}
    (hyU : y ∈ U.toSubmodule) (hy0 : y ≠ 0) (hy : IsPowSing n ν y) :
    ν = ((μ.1 : ℤ), (μ.2 : ℤ)) := by
  have h0 : 0 ≤ ν.1 := by
    have := pow_ihw_wt_nonneg hy0 hy.1 (hy.2 0); rwa [g2WtCoord_zero] at this
  have h1 : 0 ≤ ν.2 := by
    have := pow_ihw_wt_nonneg hy0 hy.1 (hy.2 1); rwa [g2WtCoord_one] at this
  set ν' : ℕ × ℕ := (ν.1.toNat, ν.2.toNat)
  have hν_eq : ν = ((ν'.1 : ℤ), (ν'.2 : ℤ)) :=
    Prod.ext (Int.toNat_of_nonneg h0).symm (Int.toNat_of_nonneg h1).symm
  have hc1 : g2Char1 (g2RatParam : RatFunc ℂ) ((ν'.1 : ℤ), (ν'.2 : ℤ)) • y =
      g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • y := by
    rw [← hν_eq, ← g2Char1PowHom_singular hy, isHWIrred_char1 hU hyU]
  have hc2 : g2Char2 (g2RatParam : RatFunc ℂ) ((ν'.1 : ℤ), (ν'.2 : ℤ)) • y =
      g2Char2 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • y := by
    rw [← hν_eq, ← g2Char2PowHom_singular hy, isHWIrred_char2 hU hyU]
  have heq := g2Char_pair_inj_rat
    (smul_left_injective (RatFunc ℂ) hy0 hc1) (smul_left_injective (RatFunc ℂ) hy0 hc2)
  rw [hν_eq, heq]

lemma isHWIrred_wt_le {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n} (hU : IsHWIrred n μ U)
    {y : g2FundPowIdx n → RatFunc ℂ} (hy : y ∈ U.toSubmodule)
    (p : g2FundPowIdx n) (hp : y p ≠ 0) :
    g2Height (g2PowWt p) ≤ g2Height ((μ.1 : ℤ), (μ.2 : ℤ)) ∧
      (g2Height (g2PowWt p) = g2Height ((μ.1 : ℤ), (μ.2 : ℤ)) →
        g2PowWt p = ((μ.1 : ℤ), (μ.2 : ℤ))) ∧
      g2Len (g2PowWt p) ≤ g2Len ((μ.1 : ℤ), (μ.2 : ℤ)) := by
  have ⟨_, x, hxU, hx0, hxSing⟩ := hU
  rw [← isHWIrred_eq_lowerSpan hU hxU hx0 hxSing] at hy
  exact lowerSpanSubmod_wt_bounds hxSing hy p hp

lemma isHWIrred_hw_unique {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n} (hU : IsHWIrred n μ U)
    {x : g2FundPowIdx n → RatFunc ℂ} (hxU : x ∈ U.toSubmodule) (hx0 : x ≠ 0)
    (hxSing : IsPowSing n ((μ.1 : ℤ), (μ.2 : ℤ)) x)
    {y : g2FundPowIdx n → RatFunc ℂ} (hyU : y ∈ U.toSubmodule)
    (hyw : ∀ p, y p ≠ 0 → g2PowWt p = ((μ.1 : ℤ), (μ.2 : ℤ))) :
    ∃ c : RatFunc ℂ, y = c • x := by
  rw [← isHWIrred_eq_lowerSpan hU hxU hx0 hxSing] at hyU
  exact lowerSpanSubmod_hw_span hxSing hyU hyw

/-! ### 4. Schur's Lemma, Uniqueness of Irreducibles, and Complete Reducibility -/

theorem schur_zero_of_ne {m n : ℕ} {μ ν : ℕ × ℕ} {U : G2PowSubmod m} {V : G2PowSubmod n}
    (hU : IsHWIrred m μ U) (hV : IsHWIrred n ν V) (hne : μ ≠ ν)
    (f : G2LusModHom g2RatParam m n) (hmap : ∀ u ∈ U.toSubmodule, f.toFun u ∈ V.toSubmodule) :
    ∀ u ∈ U.toSubmodule, f.toFun u = 0 := by
  intro u hu
  by_contra hfu0
  have h1 : g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • f.toFun u =
      g2Char1 (g2RatParam : RatFunc ℂ) ((ν.1 : ℤ), (ν.2 : ℤ)) • f.toFun u := by
    have hnat := congrArg (fun L ↦ L.toFun u) (g2Char1PowHom_natural f)
    simp only [G2LusModHom.comp_toFun, LinearMap.comp_apply] at hnat
    rw [← map_smul, ← isHWIrred_char1 hU hu, hnat, isHWIrred_char1 hV (hmap u hu)]
  have h2 : g2Char2 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • f.toFun u =
      g2Char2 (g2RatParam : RatFunc ℂ) ((ν.1 : ℤ), (ν.2 : ℤ)) • f.toFun u := by
    have hnat := congrArg (fun L ↦ L.toFun u) (g2Char2PowHom_natural f)
    simp only [G2LusModHom.comp_toFun, LinearMap.comp_apply] at hnat
    rw [← map_smul, ← isHWIrred_char2 hU hu, hnat, isHWIrred_char2 hV (hmap u hu)]
  exact hne (g2Char_pair_inj_rat
    (smul_left_injective (RatFunc ℂ) hfu0 h1) (smul_left_injective (RatFunc ℂ) hfu0 h2))

theorem schur_scalar_of_eq {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n} (hU : IsHWIrred n μ U)
    (f : G2LusModHom g2RatParam n n) (hmap : ∀ u ∈ U.toSubmodule, f.toFun u ∈ U.toSubmodule) :
    ∃ c : RatFunc ℂ, ∀ u ∈ U.toSubmodule, f.toFun u = c • u := by
  have ⟨hIrr, x, hxU, hx0, hxSing⟩ := hU
  have hfx_wt : ∀ p, f.toFun x p ≠ 0 → g2PowWt p = ((μ.1 : ℤ), (μ.2 : ℤ)) := by
    intro p hp
    have hexp : x = ∑ a : g2FundPowIdx n, x a • Pi.single a 1 := by
      funext a; simp [Pi.single_apply]
    rw [hexp, map_sum, Finset.sum_apply] at hp
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at ha
    rw [f.map_wt a p (right_ne_zero_of_mul ha), hxSing.1 a (left_ne_zero_of_mul ha)]
  obtain ⟨c, hc⟩ := isHWIrred_hw_unique hU hxU hx0 hxSing (hmap x hxU) hfx_wt
  refine ⟨c, fun u hu ↦ ?_⟩
  let K := U.inf (kerSubmod (f - c • G2LusModHom.id g2RatParam n))
  have hxK : x ∈ K.toSubmodule := by
    refine ⟨hxU, ?_⟩
    change f.toFun x - c • x = 0
    rw [hc, sub_self]
  have hKeq : K = U := by
    rcases hIrr.2 K (fun _ h ↦ h.1) with hbot | heq
    · exfalso; rw [hbot, Submodule.mem_bot] at hxK; exact hx0 hxK
    · exact heq
  have huK : u ∈ K.toSubmodule := by rw [hKeq]; exact hu
  exact sub_eq_zero.mp huK.2

/-- **Uniqueness of Generic Highest-Weight Irreducibles**: any two irreducibles of the same
highest weight `μ` in $P_{n_1}$ and $P_{n_2}$ are isomorphic via explicit mutually inverse
`G2LusModHom`s. -/
theorem isHWIrred_iso {n₁ n₂ : ℕ} {μ : ℕ × ℕ}
    {U₁ : G2PowSubmod n₁} {U₂ : G2PowSubmod n₂}
    (hU₁ : IsHWIrred n₁ μ U₁) (hU₂ : IsHWIrred n₂ μ U₂) :
    ∃ (f : G2LusModHom g2RatParam n₁ n₂) (g : G2LusModHom g2RatParam n₂ n₁),
      (∀ u ∈ U₁.toSubmodule, f.toFun u ∈ U₂.toSubmodule) ∧
      (∀ v ∈ U₂.toSubmodule, g.toFun v ∈ U₁.toSubmodule) ∧
      g.comp f = U₁.proj ∧ f.comp g = U₂.proj := by
  have ⟨hIrr₁, x₁, hx₁U, hx₁0, hx₁Sing⟩ := hU₁
  have ⟨hIrr₂, x₂, hx₂U, hx₂0, hx₂Sing⟩ := hU₂
  let D : Submodule (RatFunc ℂ)
      ((g2FundPowIdx n₁ → RatFunc ℂ) × (g2FundPowIdx n₂ → RatFunc ℂ)) :=
    Submodule.span (RatFunc ℂ)
      (Set.range fun w : List (Fin 2) ↦
        (evalWordList (g2PowActF g2RatParam n₁) w x₁,
         evalWordList (g2PowActF g2RatParam n₂) w x₂))
  have hD_ind :
      ∀ {P : ((g2FundPowIdx n₁ → RatFunc ℂ) ×
        (g2FundPowIdx n₂ → RatFunc ℂ)) → Prop},
      P 0 → (∀ a b, P a → P b → P (a + b)) →
      (∀ (c : RatFunc ℂ) a, P a → P (c • a)) →
      (∀ w : List (Fin 2), P (evalWordList (g2PowActF g2RatParam n₁) w x₁,
        evalWordList (g2PowActF g2RatParam n₂) w x₂)) → ∀ z ∈ D, P z := by
    intro P h0 hadd hsmul hgen z hz
    refine Submodule.span_induction ?_ h0 (fun a b _ _ ha hb ↦ hadd a b ha hb)
      (fun c a _ ha ↦ hsmul c a ha) hz
    rintro _ ⟨w, rfl⟩; exact hgen w
  have hD_lin : ∀ (L₁ : Module.End (RatFunc ℂ) (g2FundPowIdx n₁ → RatFunc ℂ))
      (L₂ : Module.End (RatFunc ℂ) (g2FundPowIdx n₂ → RatFunc ℂ)),
      (∀ w : List (Fin 2), (L₁ (evalWordList (g2PowActF g2RatParam n₁) w x₁),
        L₂ (evalWordList (g2PowActF g2RatParam n₂) w x₂)) ∈ D) →
      ∀ {z}, z ∈ D → (L₁ z.1, L₂ z.2) ∈ D := by
    intro L₁ L₂ hgen z hz
    exact hD_ind (P := fun z ↦ (L₁ z.1, L₂ z.2) ∈ D)
      (by simp only [Prod.fst_zero, Prod.snd_zero, map_zero]; exact D.zero_mem)
      (fun a b ha hb ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add]; exact D.add_mem ha hb)
      (fun c a ha ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul]; exact D.smul_mem c ha)
      hgen z hz
  have hD_wt : ∀ (ν : ℤ × ℤ) {z}, z ∈ D →
      (g2WtProj n₁ ν z.1, g2WtProj n₂ ν z.2) ∈ D := fun ν ↦ hD_lin _ _ fun w ↦ by
    by_cases hμ : ((μ.1 : ℤ), (μ.2 : ℤ)) - g2WordWeight w = ν
    · rw [g2WtProj_eq_self_of_wt (fun p hp ↦ (evalWordF_wt hx₁Sing.1 w p hp).trans hμ),
        g2WtProj_eq_self_of_wt (fun p hp ↦ (evalWordF_wt hx₂Sing.1 w p hp).trans hμ)]
      exact Submodule.subset_span ⟨w, rfl⟩
    · rw [g2WtProj_eq_zero_of_wt_ne (evalWordF_wt hx₁Sing.1 w) hμ,
        g2WtProj_eq_zero_of_wt_ne (evalWordF_wt hx₂Sing.1 w) hμ]
      exact D.zero_mem
  have hD_diag : ∀ (c : ℤ × ℤ → RatFunc ℂ) {z}, z ∈ D →
      (diagEnd (fun p ↦ c (g2PowWt p)) z.1, diagEnd (fun p ↦ c (g2PowWt p)) z.2) ∈ D := by
    intro c z hz
    set S := Finset.univ.image (g2PowWt (n := n₁)) ∪ Finset.univ.image (g2PowWt (n := n₂))
    have hdiag_sum : ∀ {k : ℕ} (hk : Finset.univ.image (g2PowWt (n := k)) ⊆ S)
        (u : g2FundPowIdx k → RatFunc ℂ),
        diagEnd (fun p ↦ c (g2PowWt p)) u = ∑ ν ∈ S, c ν • g2WtProj k ν u := by
      intro k hk u; funext p
      rw [diagEnd_apply, Finset.sum_apply, Finset.sum_eq_single (g2PowWt p)]
      · simp
      · intro ν _ hν; simp [Ne.symm hν]
      · intro hm; exact (hm (hk (Finset.mem_image_of_mem _ (Finset.mem_univ p)))).elim
    rw [hdiag_sum Finset.subset_union_left, hdiag_sum Finset.subset_union_right]
    have hpair :
        (∑ ν ∈ S, c ν • g2WtProj n₁ ν z.1, ∑ ν ∈ S, c ν • g2WtProj n₂ ν z.2) =
        ∑ ν ∈ S, c ν • (g2WtProj n₁ ν z.1, g2WtProj n₂ ν z.2) :=
      Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
    rw [hpair]; exact D.sum_mem fun ν _ ↦ D.smul_mem (c ν) (hD_wt ν hz)
  have hD_F : ∀ (i : Fin 2) {z}, z ∈ D →
      (g2PowActF g2RatParam n₁ i z.1, g2PowActF g2RatParam n₂ i z.2) ∈ D := fun i ↦
    hD_lin _ _ fun w ↦ Submodule.subset_span ⟨i :: w, rfl⟩
  have hD_E : ∀ (i : Fin 2) {z}, z ∈ D →
      (g2PowActE g2RatParam n₁ i z.1, g2PowActE g2RatParam n₂ i z.2) ∈ D := fun i ↦
    hD_lin _ _ fun w ↦ by
      induction w with
      | nil =>
        simp only [evalWordList_nil, LinearMap.id_apply, hx₁Sing.2 i, hx₂Sing.2 i]
        exact D.zero_mem
      | cons j w ih =>
        simp only [evalWordList_cons, LinearMap.comp_apply]
        set u₁ := evalWordList (g2PowActF g2RatParam n₁) w x₁
        set u₂ := evalWordList (g2PowActF g2RatParam n₂) w x₂
        have huD : (u₁, u₂) ∈ D := Submodule.subset_span ⟨w, rfl⟩
        have hc₁ := eq_add_of_sub_eq' (congrArg (fun L ↦ L u₁)
          ((g2Pow_spec g2RatParam_valid g2RatParam_sq_add_one_ne_zero n₁).2.2.1 i j))
        have hc₂ := eq_add_of_sub_eq' (congrArg (fun L ↦ L u₂)
          ((g2Pow_spec g2RatParam_valid g2RatParam_sq_add_one_ne_zero n₂).2.2.1 i j))
        change g2PowActE g2RatParam n₁ i (g2PowActF g2RatParam n₁ j u₁) = _ at hc₁
        change g2PowActE g2RatParam n₂ i (g2PowActF g2RatParam n₂ j u₂) = _ at hc₂
        rw [hc₁, hc₂]
        change (g2PowActF g2RatParam n₁ j (g2PowActE g2RatParam n₁ i u₁),
            g2PowActF g2RatParam n₂ j (g2PowActE g2RatParam n₂ i u₂)) + (_, _) ∈ D
        refine D.add_mem (hD_F j ih) ?_
        split_ifs
        · simp only [LinearMap.smul_apply, LinearMap.sub_apply]
          exact D.smul_mem _ (D.sub_mem
            (hD_diag
              (fun ν ↦ (g2RatParam : RatFunc ℂ) ^ g2WeightForm3 ν (g2SimpleRoot i)) huD)
            (hD_diag
              (fun ν ↦ (g2RatParam : RatFunc ℂ) ^ (-g2WeightForm3 ν (g2SimpleRoot i))) huD))
        · simp only [LinearMap.zero_apply]; exact D.zero_mem
  have hD_hw : ∀ z ∈ D,
      ∃ c : RatFunc ℂ, (g2WtProj n₁ ((μ.1 : ℤ), (μ.2 : ℤ)) z.1,
        g2WtProj n₂ ((μ.1 : ℤ), (μ.2 : ℤ)) z.2) = c • (x₁, x₂) := by
    refine hD_ind ⟨0, by simp⟩
      (fun _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
        exact congrArg₂ (· + ·) h₁ h₂⟩)
      (fun a _ ⟨c, hc⟩ ↦ ⟨a * c, by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, mul_smul]
        exact congrArg (a • ·) hc⟩)
      (fun w ↦ ?_)
    cases w with
    | nil =>
      refine ⟨1, Prod.ext ?_ ?_⟩
      · simp only [evalWordList_nil, LinearMap.id_apply, one_smul]
        exact g2WtProj_eq_self_of_wt hx₁Sing.1
      · simp only [evalWordList_nil, LinearMap.id_apply, one_smul]
        exact g2WtProj_eq_self_of_wt hx₂Sing.1
    | cons i w =>
      have hne : ((μ.1 : ℤ), (μ.2 : ℤ)) - g2WordWeight (i :: w) ≠
          ((μ.1 : ℤ), (μ.2 : ℤ)) := by
        intro h; have := congrArg g2Height h; rw [g2Height_sub] at this
        have := g2WordWeight_height_pos (List.cons_ne_nil i w); omega
      refine ⟨0, Prod.ext ?_ ?_⟩
      · simp only [zero_smul]
        exact g2WtProj_eq_zero_of_wt_ne (evalWordF_wt hx₁Sing.1 (i :: w)) hne
      · simp only [zero_smul]
        exact g2WtProj_eq_zero_of_wt_ne (evalWordF_wt hx₂Sing.1 (i :: w)) hne
  have hD_le1 : ∀ z ∈ D, z.1 ∈ U₁.toSubmodule :=
    hD_ind U₁.toSubmodule.zero_mem (fun _ _ ↦ U₁.toSubmodule.add_mem)
      (fun c _ ↦ U₁.toSubmodule.smul_mem c)
      (fun w ↦ lowerSpanSubmod_le hx₁Sing hx₁U (Submodule.subset_span ⟨w, rfl⟩))
  have hD_le2 : ∀ z ∈ D, z.2 ∈ U₂.toSubmodule :=
    hD_ind U₂.toSubmodule.zero_mem (fun _ _ ↦ U₂.toSubmodule.add_mem)
      (fun c _ ↦ U₂.toSubmodule.smul_mem c)
      (fun w ↦ lowerSpanSubmod_le hx₂Sing hx₂U (Submodule.subset_span ⟨w, rfl⟩))
  have hD_inj1 : ∀ y, (0, y) ∈ D → y = 0 := by
    let K₂ : G2PowSubmod n₂ :=
      { toSubmodule :=
          { carrier := { y | (0, y) ∈ D }
            add_mem' := fun ha hb ↦ by simpa using D.add_mem ha hb
            zero_mem' := D.zero_mem
            smul_mem' := fun c _ ha ↦ by simpa using D.smul_mem c ha }
        wt_mem := fun ν _ hy ↦ by simpa using hD_wt ν hy
        actE_mem := fun i _ hy ↦ by simpa using hD_E i hy
        actF_mem := fun i _ hy ↦ by simpa using hD_F i hy }
    rcases hIrr₂.2 K₂ (fun y hy ↦ hD_le2 (0, y) hy) with hbot | heq
    · intro y hy; have h : y ∈ K₂.toSubmodule := hy; rwa [hbot, Submodule.mem_bot] at h
    · exfalso
      have h0x : (0, x₂) ∈ D := show x₂ ∈ K₂.toSubmodule by rw [heq]; exact hx₂U
      obtain ⟨c, hc⟩ := hD_hw (0, x₂) h0x
      have hfst := congrArg _root_.Prod.fst hc; have hsnd := congrArg _root_.Prod.snd hc
      simp only [map_zero, Prod.smul_fst, Prod.smul_snd] at hfst hsnd
      have hc0 : c = 0 := (smul_eq_zero.mp hfst.symm).resolve_right hx₁0
      rw [hc0, zero_smul, g2WtProj_eq_self_of_wt hx₂Sing.1] at hsnd
      exact hx₂0 hsnd
  have hD_inj2 : ∀ y, (y, 0) ∈ D → y = 0 := by
    let K₁ : G2PowSubmod n₁ :=
      { toSubmodule :=
          { carrier := { y | (y, 0) ∈ D }
            add_mem' := fun ha hb ↦ by simpa using D.add_mem ha hb
            zero_mem' := D.zero_mem
            smul_mem' := fun c _ ha ↦ by simpa using D.smul_mem c ha }
        wt_mem := fun ν _ hy ↦ by simpa using hD_wt ν hy
        actE_mem := fun i _ hy ↦ by simpa using hD_E i hy
        actF_mem := fun i _ hy ↦ by simpa using hD_F i hy }
    rcases hIrr₁.2 K₁ (fun y hy ↦ hD_le1 (y, 0) hy) with hbot | heq
    · intro y hy; have h : y ∈ K₁.toSubmodule := hy; rwa [hbot, Submodule.mem_bot] at h
    · exfalso
      have hx0 : (x₁, 0) ∈ D := show x₁ ∈ K₁.toSubmodule by rw [heq]; exact hx₁U
      obtain ⟨c, hc⟩ := hD_hw (x₁, 0) hx0
      have hfst := congrArg _root_.Prod.fst hc; have hsnd := congrArg _root_.Prod.snd hc
      simp only [map_zero, Prod.smul_fst, Prod.smul_snd] at hfst hsnd
      have hc0 : c = 0 := (smul_eq_zero.mp hsnd.symm).resolve_right hx₂0
      rw [hc0, zero_smul, g2WtProj_eq_self_of_wt hx₁Sing.1] at hfst
      exact hx₁0 hfst
  let π₁ : D →ₗ[RatFunc ℂ] U₁.toSubmodule :=
    { toFun := fun z ↦ ⟨z.1.1, hD_le1 z.1 z.2⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  let π₂ : D →ₗ[RatFunc ℂ] U₂.toSubmodule :=
    { toFun := fun z ↦ ⟨z.1.2, hD_le2 z.1 z.2⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hπ₁_bij : Function.Bijective π₁ := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · have h1 : (a - b).1.1 = 0 := sub_eq_zero.mpr (congrArg Subtype.val hab)
      exact sub_eq_zero.mp (Subtype.ext (Prod.ext h1 (hD_inj1 _ (h1 ▸ (a - b).2))))
    · rw [← isHWIrred_eq_lowerSpan hU₁ hx₁U hx₁0 hx₁Sing] at hu
      obtain ⟨v, hv⟩ : ∃ v, (u, v) ∈ D := Submodule.span_induction
        (by rintro _ ⟨w, rfl⟩; exact ⟨_, Submodule.subset_span ⟨w, rfl⟩⟩)
        ⟨0, D.zero_mem⟩
        (fun _ _ _ _ ⟨va, ha⟩ ⟨vb, hb⟩ ↦ ⟨va + vb, D.add_mem ha hb⟩)
        (fun c _ _ ⟨va, ha⟩ ↦ ⟨c • va, D.smul_mem c ha⟩) hu
      exact ⟨⟨(u, v), hv⟩, rfl⟩
  have hπ₂_bij : Function.Bijective π₂ := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · have h2 : (a - b).1.2 = 0 := sub_eq_zero.mpr (congrArg Subtype.val hab)
      exact sub_eq_zero.mp (Subtype.ext (Prod.ext (hD_inj2 _ (h2 ▸ (a - b).2)) h2))
    · rw [← isHWIrred_eq_lowerSpan hU₂ hx₂U hx₂0 hx₂Sing] at hv
      obtain ⟨u, hu⟩ : ∃ u, (u, v) ∈ D := Submodule.span_induction
        (by rintro _ ⟨w, rfl⟩; exact ⟨_, Submodule.subset_span ⟨w, rfl⟩⟩)
        ⟨0, D.zero_mem⟩
        (fun _ _ _ _ ⟨ua, ha⟩ ⟨ub, hb⟩ ↦ ⟨ua + ub, D.add_mem ha hb⟩)
        (fun c _ _ ⟨ua, ha⟩ ↦ ⟨c • ua, D.smul_mem c ha⟩) hv
      exact ⟨⟨(u, v), hu⟩, rfl⟩
  let e₁ := LinearEquiv.ofBijective π₁ hπ₁_bij
  let e₂ := LinearEquiv.ofBijective π₂ hπ₂_bij
  let φ : U₁.toSubmodule ≃ₗ[RatFunc ℂ] U₂.toSubmodule := e₁.symm.trans e₂
  have hφ_mem : ∀ u : U₁.toSubmodule, (u.1, (φ u).1) ∈ D := fun u ↦ by
    have h1 : (e₁.symm u).1.1 = u.1 := congrArg Subtype.val (e₁.apply_symm_apply u)
    have hmem := (e₁.symm u).2; rwa [← h1]
  let p₁ := Submodule.projectionOnto U₁.toSubmodule U₁.orth.toSubmodule U₁.isCompl_orth
  let p₂ := Submodule.projectionOnto U₂.toSubmodule U₂.orth.toSubmodule U₂.isCompl_orth
  let fL : (g2FundPowIdx n₁ → RatFunc ℂ) →ₗ[RatFunc ℂ] _ :=
    U₂.toSubmodule.subtype ∘ₗ φ.toLinearMap ∘ₗ p₁
  let gL : (g2FundPowIdx n₂ → RatFunc ℂ) →ₗ[RatFunc ℂ] _ :=
    U₁.toSubmodule.subtype ∘ₗ φ.symm.toLinearMap ∘ₗ p₂
  have hfL_mem : ∀ u, (U₁.proj.toFun u, fL u) ∈ D := fun u ↦ by
    rw [U₁.proj_toFun]; exact hφ_mem (p₁ u)
  have hgL_mem : ∀ v, (gL v, U₂.proj.toFun v) ∈ D := fun v ↦ by
    have h := hφ_mem (φ.symm (p₂ v))
    rw [LinearEquiv.apply_symm_apply] at h; rw [U₂.proj_toFun]; exact h
  have hfL_comm : ∀ L₁ L₂, U₁.proj.toFun ∘ₗ L₁ = L₁ ∘ₗ U₁.proj.toFun →
      (∀ z ∈ D, (L₁ z.1, L₂ z.2) ∈ D) → fL ∘ₗ L₁ = L₂ ∘ₗ fL := by
    intro L₁ L₂ hP hLD; refine LinearMap.ext fun u ↦ ?_
    have h1 := hfL_mem (L₁ u)
    have hPu := congrArg (fun M ↦ M u) hP
    simp only [LinearMap.comp_apply] at hPu
    rw [hPu] at h1
    have hdiff := D.sub_mem h1 (hLD _ (hfL_mem u))
    simp only [Prod.mk_sub_mk, sub_self] at hdiff
    exact sub_eq_zero.mp (hD_inj1 _ hdiff)
  have hgL_comm : ∀ L₁ L₂, U₂.proj.toFun ∘ₗ L₂ = L₂ ∘ₗ U₂.proj.toFun →
      (∀ z ∈ D, (L₁ z.1, L₂ z.2) ∈ D) → gL ∘ₗ L₂ = L₁ ∘ₗ gL := by
    intro L₁ L₂ hP hLD; refine LinearMap.ext fun v ↦ ?_
    have h1 := hgL_mem (L₂ v)
    have hPv := congrArg (fun M ↦ M v) hP
    simp only [LinearMap.comp_apply] at hPv
    rw [hPv] at h1
    have hdiff := D.sub_mem h1 (hLD _ (hgL_mem v))
    simp only [Prod.mk_sub_mk, sub_self] at hdiff
    exact sub_eq_zero.mp (hD_inj2 _ hdiff)
  refine ⟨g2ModHomOfComm fL
      (fun ν ↦ hfL_comm _ _ (U₁.proj.map_wtProj ν) (fun _ hz ↦ hD_wt ν hz))
      (fun i ↦ hfL_comm _ _ (by simpa [divPowE_one] using U₁.proj.map_divPowE i 1)
        (fun _ hz ↦ hD_E i hz))
      (fun i ↦ hfL_comm _ _ (by simpa [divPowF_one] using U₁.proj.map_divPowF i 1)
        (fun _ hz ↦ hD_F i hz)),
    g2ModHomOfComm gL
      (fun ν ↦ hgL_comm _ _ (U₂.proj.map_wtProj ν) (fun _ hz ↦ hD_wt ν hz))
      (fun i ↦ hgL_comm _ _ (by simpa [divPowE_one] using U₂.proj.map_divPowE i 1)
        (fun _ hz ↦ hD_E i hz))
      (fun i ↦ hgL_comm _ _ (by simpa [divPowF_one] using U₂.proj.map_divPowF i 1)
        (fun _ hz ↦ hD_F i hz)),
    fun u _ ↦ (φ _).2, fun v _ ↦ (φ.symm _).2, ?_, ?_⟩
  · apply G2LusModHom.ext; refine LinearMap.ext fun u ↦ ?_
    rw [G2LusModHom.comp_toFun, g2ModHomOfComm_toFun, g2ModHomOfComm_toFun, U₁.proj_toFun]
    dsimp only [fL, gL, p₁, p₂, projLin, LinearMap.comp_apply,
      Submodule.coe_subtype, LinearEquiv.coe_coe]
    rw [Submodule.projectionOnto_apply_left U₂.isCompl_orth, LinearEquiv.symm_apply_apply]
  · apply G2LusModHom.ext; refine LinearMap.ext fun v ↦ ?_
    rw [G2LusModHom.comp_toFun, g2ModHomOfComm_toFun, g2ModHomOfComm_toFun, U₂.proj_toFun]
    dsimp only [fL, gL, p₁, p₂, projLin, LinearMap.comp_apply,
      Submodule.coe_subtype, LinearEquiv.coe_coe]
    rw [Submodule.projectionOnto_apply_left U₁.isCompl_orth, LinearEquiv.apply_symm_apply]

/-- **Complete Reducibility of Generic Tensor Powers**: every submodule `U` of $P_n$ decomposes as
an orthogonal direct sum of `IsHWIrred` submodules, whose projections sum to `U.proj`. -/
theorem exists_orth_decomp_irred {n : ℕ} (U : G2PowSubmod n) :
    ∃ L : List ((ℕ × ℕ) × G2PowSubmod n),
      (∀ p ∈ L, IsHWIrred n p.1 p.2 ∧ p.2 ≤ U) ∧
      L.Pairwise (fun p q ↦ p.2 ≤ q.2.orth) ∧
      U.proj = (L.map (fun p ↦ p.2.proj)).sum := by
  classical
  suffices ∀ d : ℕ, ∀ U : G2PowSubmod n, Module.finrank (RatFunc ℂ) U.toSubmodule = d →
      ∃ L : List ((ℕ × ℕ) × G2PowSubmod n),
        (∀ p ∈ L, IsHWIrred n p.1 p.2 ∧ p.2 ≤ U) ∧
        L.Pairwise (fun p q ↦ p.2 ≤ q.2.orth) ∧
        U.proj = (L.map (fun p ↦ p.2.proj)).sum from
    this (Module.finrank (RatFunc ℂ) U.toSubmodule) U rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro U hd
    by_cases hbot : U.toSubmodule = ⊥
    · refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      have hU : U = bot n := G2PowSubmod.ext hbot
      rw [hU, proj_bot]; rfl
    · have hpos : 0 < Module.finrank (RatFunc ℂ) U.toSubmodule :=
        Nat.pos_of_ne_zero fun h0 ↦ hbot (Submodule.finrank_eq_zero.mp h0)
      have hex_min : ∃ k : ℕ, 0 < k ∧
          ∃ V : G2PowSubmod n, V ≤ U ∧ Module.finrank (RatFunc ℂ) V.toSubmodule = k :=
        ⟨Module.finrank (RatFunc ℂ) U.toSubmodule, hpos, U, le_refl _, rfl⟩
      set k₀ := Nat.find hex_min
      obtain ⟨hk₀_pos, V, hVU, hVrk⟩ := Nat.find_spec hex_min
      have hV_ne : V.toSubmodule ≠ ⊥ := by
        intro h0; rw [h0, finrank_bot] at hVrk; omega
      have hV_irred : IsIrredSubmod V := by
        refine ⟨hV_ne, fun W hWV ↦ ?_⟩
        by_cases hW0 : W.toSubmodule = ⊥
        · exact Or.inl hW0
        · right
          have hW_pos : 0 < Module.finrank (RatFunc ℂ) W.toSubmodule :=
            Nat.pos_of_ne_zero fun h0 ↦ hW0 (Submodule.finrank_eq_zero.mp h0)
          have hW_le : Module.finrank (RatFunc ℂ) W.toSubmodule ≤ k₀ :=
            le_trans (Submodule.finrank_mono hWV) (le_of_eq hVrk)
          have hW_ge : k₀ ≤ Module.finrank (RatFunc ℂ) W.toSubmodule :=
            Nat.find_min' hex_min ⟨hW_pos, W, le_trans hWV hVU, rfl⟩
          exact G2PowSubmod.ext (Submodule.eq_of_le_of_finrank_eq hWV (by omega))
      obtain ⟨μ, x, hxV, hx0, hxSing⟩ := exists_sing_of_ne_bot V hV_ne
      have hV_hw : IsHWIrred n μ V := ⟨hV_irred, x, hxV, hx0, hxSing⟩
      let W := U.inf V.orth
      have hWU : W ≤ U := fun _ h ↦ h.1
      have hW_lt : Module.finrank (RatFunc ℂ) W.toSubmodule < d := by
        have hsup : V.toSubmodule ⊔ W.toSubmodule = U.toSubmodule := by
          refine le_antisymm (sup_le hVU hWU) fun u hu ↦ ?_
          have hsp : u ∈ V.toSubmodule ⊔ V.orth.toSubmodule := by
            rw [V.isCompl_orth.codisjoint.eq_top]; trivial
          obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hsp
          have hwU : w ∈ U.toSubmodule := by
            have : w = (v + w) - v := by abel
            rw [this]; exact U.toSubmodule.sub_mem hu (hVU hv)
          exact Submodule.add_mem_sup hv ⟨hwU, hw⟩
        have hinf : V.toSubmodule ⊓ W.toSubmodule = ⊥ := by
          rw [eq_bot_iff]
          intro u ⟨huV, huW⟩
          exact (Submodule.disjoint_def.mp V.isCompl_orth.disjoint) u huV huW.2
        have hrk := Submodule.finrank_sup_add_finrank_inf_eq V.toSubmodule W.toSubmodule
        rw [hsup, hinf, finrank_bot, add_zero, hd, hVrk] at hrk
        omega
      obtain ⟨L', hL'_mem, hL'_orth, hL'_sum⟩ := ih _ hW_lt W rfl
      refine ⟨(μ, V) :: L', ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hV_hw, hVU⟩
        · exact ⟨(hL'_mem p hp').1, le_trans (hL'_mem p hp').2 hWU⟩
      · refine List.Pairwise.cons (fun q hq ↦ ?_) hL'_orth
        exact le_orth_comm.mpr (le_trans (hL'_mem q hq).2 (fun _ h ↦ h.2))
      · rw [List.map_cons, List.sum_cons, ← hL'_sum, proj_split_le hVU]

/-- Any `IsHWIrred n μ V` submodule of `U` lies inside `U.isotypic μ`, and any `IsHWIrred n ν V`
with `ν ≠ μ` is orthogonal to `U.isotypic μ`. -/
lemma isHWIrred_le_isotypic {n : ℕ} {μ : ℕ × ℕ} {U V : G2PowSubmod n}
    (hV : IsHWIrred n μ V) (hVU : V ≤ U) : V ≤ U.isotypic μ := by
  intro v hv
  refine ⟨⟨hVU hv, ?_⟩, ?_⟩
  · change (g2Char1PowHom n).toFun v -
      g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • v = 0
    rw [isHWIrred_char1 hV hv, sub_self]
  · change (g2Char2PowHom n).toFun v -
      g2Char2 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • v = 0
    rw [isHWIrred_char2 hV hv, sub_self]

lemma isotypic_disjoint_of_ne {n : ℕ} {μ ν : ℕ × ℕ} {U V : G2PowSubmod n}
    (hV : IsHWIrred n ν V) (hne : μ ≠ ν) : (U.isotypic μ).inf V = bot n := by
  apply G2PowSubmod.ext
  rw [bot_toSubmodule, eq_bot_iff]
  intro u ⟨huI, huV⟩
  by_contra hu0
  have h1 : g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • u =
      g2Char1 (g2RatParam : RatFunc ℂ) ((ν.1 : ℤ), (ν.2 : ℤ)) • u := by
    have hI1 : (g2Char1PowHom n).toFun u =
        g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • u :=
      sub_eq_zero.mp huI.1.2
    rw [← hI1, isHWIrred_char1 hV huV]
  have h2 : g2Char2 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • u =
      g2Char2 (g2RatParam : RatFunc ℂ) ((ν.1 : ℤ), (ν.2 : ℤ)) • u := by
    have hI2 : (g2Char2PowHom n).toFun u =
        g2Char2 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • u :=
      sub_eq_zero.mp huI.2
    rw [← hI2, isHWIrred_char2 hV huV]
  exact hne (g2Char_pair_inj_rat
    (smul_left_injective (RatFunc ℂ) hu0 h1) (smul_left_injective (RatFunc ℂ) hu0 h2))

/-- Distinct isotypic components of `U` are pairwise orthogonal under `powFormK`. -/
theorem isotypic_orth_of_ne {n : ℕ} (U : G2PowSubmod n) {μ ν : ℕ × ℕ} (hne : μ ≠ ν) :
    U.isotypic μ ≤ (U.isotypic ν).orth := by
  obtain ⟨L, hL_mem, hL_orth, hL_sum⟩ := exists_orth_decomp_irred (U.isotypic μ)
  obtain ⟨L', hL'_mem, hL'_orth, hL'_sum⟩ := exists_orth_decomp_irred (U.isotypic ν)
  have hL_wt : ∀ p ∈ L, p.1 = μ := by
    intro p hp; by_contra hne'
    have hdisj := isotypic_disjoint_of_ne (U := U) (hL_mem p hp).1 (Ne.symm hne')
    have hinf : (U.isotypic μ).inf p.2 = p.2 := G2PowSubmod.ext (inf_eq_right.mpr (hL_mem p hp).2)
    rw [hinf] at hdisj
    exact (hL_mem p hp).1.1.1 (congrArg G2PowSubmod.toSubmodule hdisj)
  have hL'_wt : ∀ q ∈ L', q.1 = ν := by
    intro q hq; by_contra hne'
    have hdisj := isotypic_disjoint_of_ne (U := U) (hL'_mem q hq).1 (Ne.symm hne')
    have hinf : (U.isotypic ν).inf q.2 = q.2 := G2PowSubmod.ext (inf_eq_right.mpr (hL'_mem q hq).2)
    rw [hinf] at hdisj
    exact (hL'_mem q hq).1.1.1 (congrArg G2PowSubmod.toSubmodule hdisj)
  intro x hx y hy
  have hproj_adj : ∀ u v : g2FundPowIdx n → RatFunc ℂ,
      powFormK u ((U.isotypic μ).proj.toFun v) = powFormK ((U.isotypic μ).proj.toFun u) v := by
    intro u v
    have hu : u = (U.isotypic μ).proj.toFun u + (u - (U.isotypic μ).proj.toFun u) := by abel
    have hv : v = (U.isotypic μ).proj.toFun v + (v - (U.isotypic μ).proj.toFun v) := by abel
    conv_lhs => rw [hu]
    conv_rhs => rw [hv]
    rw [powFormK_add_left, powFormK_add_right]
    have h01 : powFormK (u - (U.isotypic μ).proj.toFun u) ((U.isotypic μ).proj.toFun v) = 0 :=
      powFormK_eq_zero_comm.mp
        ((U.isotypic μ).sub_proj_mem_orth u _ ((U.isotypic μ).proj_mem v))
    have h02 : powFormK ((U.isotypic μ).proj.toFun u) (v - (U.isotypic μ).proj.toFun v) = 0 :=
      (U.isotypic μ).sub_proj_mem_orth v _ ((U.isotypic μ).proj_mem u)
    rw [h01, h02, add_zero]
  have hproj_y : (U.isotypic μ).proj.toFun y = 0 := by
    have hpy : y = (L'.map (fun q : (ℕ × ℕ) × G2PowSubmod n ↦ q.2.proj)).sum.toFun y := by
      rw [← hL'_sum, (U.isotypic ν).proj_apply_mem hy]
    have hzero_q : ∀ q ∈ L', ∀ b ∈ q.2.toSubmodule, (U.isotypic μ).proj.toFun b = 0 := by
      intro q hq b hb
      have hq_nu : IsHWIrred n ν q.2 := by rw [← hL'_wt q hq]; exact (hL'_mem q hq).1
      have hzero_p : ∀ r ∈ L, r.2.proj.toFun b = 0 := fun r hr ↦
        schur_zero_of_ne hq_nu (by rw [← hL_wt r hr]; exact (hL_mem r hr).1) hne.symm
          r.2.proj (fun z _ ↦ r.2.proj_mem z) b hb
      rw [hL_sum]
      clear hL_sum hL_orth hL'_sum hL'_orth hproj_adj hpy
      induction L with
      | nil => simp
      | cons r rs ih =>
        rw [List.map_cons, List.sum_cons, G2LusModHom.add_toFun, LinearMap.add_apply,
          hzero_p r List.mem_cons_self, zero_add]
        exact ih (fun t ht ↦ hL_mem t (List.mem_cons_of_mem r ht))
          (fun t ht ↦ hL_wt t (List.mem_cons_of_mem r ht))
          (fun t ht ↦ hzero_p t (List.mem_cons_of_mem r ht))
    rw [hpy]
    clear hL'_sum hL'_orth hL_sum hL_orth hproj_adj hpy
    induction L' with
    | nil => simp
    | cons q qs ih =>
      rw [List.map_cons, List.sum_cons, G2LusModHom.add_toFun, LinearMap.add_apply, map_add,
        hzero_q q List.mem_cons_self _ (q.2.proj_mem y), zero_add]
      exact ih (fun r hr ↦ hL'_mem r (List.mem_cons_of_mem q hr))
        (fun r hr ↦ hL'_wt r (List.mem_cons_of_mem q hr))
        (fun r hr ↦ hzero_q r (List.mem_cons_of_mem q hr))
  rw [← (U.isotypic μ).proj_apply_mem hx, hproj_adj, hproj_y]
  change ∑ p : g2FundPowIdx n, g2PowFormWt g2RatParam p * conjRatFunc 0 * x p = 0
  simp

/-- Projection decomposition of `U` into its isotypic components over a finite set `S` containing
all irreducible constituent weights of `U`. -/
theorem proj_eq_sum_isotypic {n : ℕ} (U : G2PowSubmod n) (S : Finset (ℕ × ℕ))
    (hS : ∀ (μ : ℕ × ℕ) (V : G2PowSubmod n), IsHWIrred n μ V → V ≤ U → μ ∈ S) :
    U.proj = ∑ μ ∈ S, (U.isotypic μ).proj := by
  obtain ⟨L, hL_mem, hL_orth, hL_sum⟩ := exists_orth_decomp_irred U
  apply G2LusModHom.ext; refine LinearMap.ext fun x ↦ ?_
  have hsplit : x ∈ U.toSubmodule ⊔ U.orth.toSubmodule := by
    rw [U.isCompl_orth.codisjoint.eq_top]; trivial
  obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hsplit
  have hsum_toFun : ∀ (T : Finset (ℕ × ℕ)),
      (∑ μ ∈ T, (U.isotypic μ).proj).toFun = ∑ μ ∈ T, (U.isotypic μ).proj.toFun := by
    intro T; classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, G2LusModHom.add_toFun, ih]
  rw [hsum_toFun, LinearMap.sum_apply, map_add, U.proj_apply_mem hu, U.proj_apply_orth hz, add_zero]
  have hz_iso : ∀ μ ∈ S, (U.isotypic μ).proj.toFun z = 0 := fun μ _ ↦
    (U.isotypic μ).proj_apply_orth
      (orth_antitone (show U.isotypic μ ≤ U from fun _ h ↦ h.1.1) hz)
  have hHu : u = (L.map (fun p : (ℕ × ℕ) × G2PowSubmod n ↦ p.2.proj)).sum.toFun u := by
    rw [← hL_sum, U.proj_apply_mem hu]
  have hsum_on_irred : ∀ p ∈ L,
      ∑ μ ∈ S, (U.isotypic μ).proj.toFun (p.2.proj.toFun u) = p.2.proj.toFun u := by
    intro p hp
    have hpS : p.1 ∈ S := hS p.1 p.2 (hL_mem p hp).1 (hL_mem p hp).2
    rw [Finset.sum_eq_single p.1]
    · exact (U.isotypic p.1).proj_apply_mem
        (isHWIrred_le_isotypic (hL_mem p hp).1 (hL_mem p hp).2 (p.2.proj_mem u))
    · intro μ _ hne
      have hle : p.2 ≤ (U.isotypic μ).orth :=
        le_trans (isHWIrred_le_isotypic (hL_mem p hp).1 (hL_mem p hp).2)
          (isotypic_orth_of_ne U (Ne.symm hne))
      exact (U.isotypic μ).proj_apply_orth (hle (p.2.proj_mem u))
    · intro hm; exact (hm hpS).elim
  have hsum_z : ∑ μ ∈ S, (U.isotypic μ).proj.toFun (u + z) =
      ∑ μ ∈ S, (U.isotypic μ).proj.toFun u :=
    Finset.sum_congr rfl fun μ hμ ↦ by rw [map_add, hz_iso μ hμ, add_zero]
  rw [hsum_z]
  conv_lhs => rw [hHu]
  conv_rhs => rw [hHu]
  clear hL_sum hL_orth hHu hu hz hz_iso hsplit
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, G2LusModHom.add_toFun, LinearMap.add_apply, map_add,
      Finset.sum_add_distrib]
    rw [hsum_on_irred p List.mem_cons_self]
    congr 1
    exact ih (fun q hq ↦ hL_mem q (List.mem_cons_of_mem p hq))
      (fun q hq ↦ hsum_on_irred q (List.mem_cons_of_mem p hq))

end G2PowSubmod
end GenericRep
end G2Quantum
end CategoryTheory
