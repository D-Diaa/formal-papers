/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.OreLocalization.EnvelopingDivisionSubalgebra
public import PaperLib.RingTheory.OreLocalization.SkewPolynomial.Iterated
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import PaperLib.RingTheory.OreLocalization.SkewPolynomial.HilbertBasis
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Bavula's Eigenvalue Theorem for Division Algebras

This module combines localization descent for enveloping algebras with the skew Hilbert basis
theorem to establish left Noetherianity of $D \otimes_k D^{\mathrm{op}}$ for division algebras
generated as left fractions by iterated skew polynomial subalgebras, develops abstract
commutative-group-graded eigenspace families (`PaperLib.Algebra.IsEigenspaceFamily`), their
realized eigenvalue subgroups and graded subalgebras, and proves Bavula's Eigenvalue Theorem
establishing finite generation of the eigenvalue groups of $k$-algebra endomorphisms and
$k$-linear derivations whenever $D \otimes_k D^{\mathrm{op}}$ is left Noetherian.

## Main definitions

- `PaperLib.Algebra.IsEigenspaceFamily`: abstract $G$-graded eigenspace families in $D$.
- `PaperLib.Algebra.IsEigenspaceFamily.eigenSubgroup`: the realized eigenvalue subgroup
  $\Gamma(E) \le G$.
- `PaperLib.Algebra.IsEigenspaceFamily.eigenSubalgebra`: the graded subalgebra
  $A_E(H) \subseteq D$.
- `PaperLib.Algebra.IsEigenspaceFamily.eigenSubalgebraConjEquiv`: conjugation ring automorphisms
  of $A_E(H)$ by homogeneous units.
- `PaperLib.AlgHom.unitEigenspace`, `PaperLib.AlgHom.eigenvalueSubgroup`: multiplicative
  eigenspaces and eigenvalue subgroup $\mathcal{E}(\tau) \le k^\times$ of $\tau : D \to_k D$.
- `PaperLib.LinearMap.mulEigenspace`, `PaperLib.LinearMap.derivationEigenvalueAddSubgroup`:
  multiplicative-indexed eigenspaces and additive eigenvalue subgroup
  $\mathcal{E}(\delta) \le (k, +)$ of a $k$-linear derivation $\delta : D \to_k D$.

## Main results

- `PaperLib.Subalgebra.IsIteratedSkewPoly.isNoetherianRing_enveloping`: left Noetherianity of
  $D \otimes_k D^{\mathrm{op}}$ when $D$ is generated as left fractions by an iterated skew
  polynomial $k$-subalgebra $A \subseteq D$.
- `PaperLib.Algebra.IsEigenspaceFamily.isNoetherianRing_eigenSubalgebra_sup_zpowers`,
  `PaperLib.Algebra.IsEigenspaceFamily.isNoetherianRing_eigenSubalgebra_of_fg`: left
  Noetherianity of $A_E(H)$ for finitely generated $H \le \Gamma(E)$.
- `PaperLib.Algebra.IsEigenspaceFamily.mem_of_mem_leftFractionDivSubalgebra`,
  `PaperLib.Algebra.IsEigenspaceFamily.leftFractionDivSubalgebra_eigenSubalgebra_lt_iff`: strict
  separation of left-fraction division subalgebras $Q_L(A_E(H))$.
- `PaperLib.Algebra.IsEigenspaceFamily.fg_eigenSubgroup`: abstract Bavula Eigenvalue Theorem
  proving finite generation of $\Gamma(E)$ when $D \otimes_k D^{\mathrm{op}}$ is left Noetherian.
- `PaperLib.AlgHom.fg_eigenvalueSubgroup`,
  `PaperLib.LinearMap.fg_derivationEigenvalueAddSubgroup`,
  `PaperLib.SigmaDerivation.fg_derivationEigenvalueAddSubgroup`: finite generation of the
  eigenvalue groups of $k$-algebra endomorphisms and $k$-linear derivations, plus iterated skew
  polynomial corollaries (`PaperLib.Subalgebra.IsIteratedSkewPoly.fg_eigenSubgroup`,
  `PaperLib.Subalgebra.IsIteratedSkewPoly.fg_eigenvalueSubgroup`,
  `PaperLib.Subalgebra.IsIteratedSkewPoly.fg_derivationEigenvalueAddSubgroup`).

## References

- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics 30, American Mathematical Society, Providence, RI, 2001. doi:10.1090/gsm/030
- K. R. Goodearl and R. B. Warfield Jr., *An Introduction to Noncommutative Noetherian Rings*,
  2nd ed., London Mathematical Society Student Texts 61, Cambridge University Press, Cambridge,
  2004. doi:10.1017/cbo9780511841699
-/

public section

namespace PaperLib

open scoped BigOperators TensorProduct

/-- If $k$ is a field, $D$ is a division $k$-algebra, and $A \subseteq D$ is an iterated skew
polynomial $k$-subalgebra (`Subalgebra.IsIteratedSkewPoly`) whose left fractions $b^{-1} a$
($a, b \in A$, $b \neq 0$) exhaust $D$, then $D \otimes_k D^{\mathrm{op}}$ is left Noetherian. -/
theorem Subalgebra.IsIteratedSkewPoly.isNoetherianRing_enveloping
    {k D : Type*} [Field k] [DivisionRing D] [Algebra k D]
    {A : _root_.Subalgebra k D} (hA : A.IsIteratedSkewPoly)
    (hfrac : ∀ d : D, ∃ a b : A, b ≠ 0 ∧ d = (b : D)⁻¹ * (a : D)) :
    IsNoetherianRing (D ⊗[k] Dᵐᵒᵖ) := by
  have : IsNoetherianRing A := hA.isNoetherianRing
  have : IsNoetherianRing (A ⊗[k] Dᵐᵒᵖ) := hA.isNoetherianRing_tensorProduct Dᵐᵒᵖ
  exact _root_.Subalgebra.isNoetherianRing_enveloping_of_subalgebra A
    (fun _ y hx ↦ A.exists_left_ore_of_isNoetherianRing y hx) hfrac

namespace Algebra

section AbstractEigenspaceFamily

variable {k D G : Type*} [CommRing k] [DivisionRing D] [Algebra k D] [CommGroup G]

variable (k) in
/-- A family $E : G \to \mathrm{AddSubgroup}\; D$ of additive subgroups of a division $k$-algebra
$D$ indexed by a commutative group $G$ is an **eigenspace family**
(`PaperLib.Algebra.IsEigenspaceFamily`) if $1 \in E_1$, $E_g \cdot E_h \subseteq E_{g h}$,
$(E_g)^{-1} \subseteq E_{g^{-1}}$, the scalar image of $k \to D$ lies in $E_1$, and distinct
weight spaces are linearly independent under finite sums. -/
@[expose] def IsEigenspaceFamily (E : G → AddSubgroup D) : Prop :=
  (1 : D) ∈ E 1 ∧
  (∀ {g h : G} {x y : D}, x ∈ E g → y ∈ E h → x * y ∈ E (g * h)) ∧
  (∀ {g : G} {x : D}, x ∈ E g → x⁻¹ ∈ E g⁻¹) ∧
  (∀ c : k, algebraMap k D c ∈ E 1) ∧
  (∀ (s : Finset G) (f : G → D), (∀ g ∈ s, f g ∈ E g) → ∑ g ∈ s, f g = 0 → ∀ g ∈ s, f g = 0)

variable (k) in
/-- Definitional unfolding of `PaperLib.Algebra.IsEigenspaceFamily`. -/
lemma isEigenspaceFamily_def (E : G → AddSubgroup D) :
    IsEigenspaceFamily k E = ((1 : D) ∈ E 1 ∧
      (∀ {g h : G} {x y : D}, x ∈ E g → y ∈ E h → x * y ∈ E (g * h)) ∧
      (∀ {g : G} {x : D}, x ∈ E g → x⁻¹ ∈ E g⁻¹) ∧ (∀ c : k, algebraMap k D c ∈ E 1) ∧
      (∀ (s : Finset G) (f : G → D), (∀ g ∈ s, f g ∈ E g) → ∑ g ∈ s, f g = 0 → ∀ g ∈ s, f g = 0)) :=
  rfl

/-- Characterization of `PaperLib.Algebra.IsEigenspaceFamily`. -/
@[grind =]
theorem isEigenspaceFamily_iff {E : G → AddSubgroup D} :
    IsEigenspaceFamily k E ↔ (1 : D) ∈ E 1 ∧
      (∀ {g h : G} {x y : D}, x ∈ E g → y ∈ E h → x * y ∈ E (g * h)) ∧
      (∀ {g : G} {x : D}, x ∈ E g → x⁻¹ ∈ E g⁻¹) ∧ (∀ c : k, algebraMap k D c ∈ E 1) ∧
      (∀ (s : Finset G) (f : G → D), (∀ g ∈ s, f g ∈ E g) → ∑ g ∈ s, f g = 0 → ∀ g ∈ s, f g = 0) :=
  Iff.rfl

namespace IsEigenspaceFamily

variable {E : G → AddSubgroup D} (hE : IsEigenspaceFamily k E)
include hE

/-- The multiplicative identity $1 \in D$ belongs to $E_1$. -/
lemma one_mem : (1 : D) ∈ E 1 := hE.1

/-- Product grading law: if $x \in E_g$ and $y \in E_h$, then $x y \in E_{g h}$. -/
lemma mul_mem {g h : G} {x y : D} (hx : x ∈ E g) (hy : y ∈ E h) : x * y ∈ E (g * h) :=
  hE.2.1 hx hy

/-- Inversion grading law: if $x \in E_g$, then $x^{-1} \in E_{g^{-1}}$. -/
lemma inv_mem {g : G} {x : D} (hx : x ∈ E g) : x⁻¹ ∈ E g⁻¹ := hE.2.2.1 hx

/-- Every scalar $\mathrm{algebraMap}\; k\; D\; c$ lies in $E_1$. -/
lemma algebraMap_mem (c : k) : algebraMap k D c ∈ E 1 := hE.2.2.2.1 c

/-- Linear independence of distinct weight spaces under finite sums. -/
lemma indep (s : Finset G) (f : G → D) (hf : ∀ g ∈ s, f g ∈ E g) (hsum : ∑ g ∈ s, f g = 0) :
    ∀ g ∈ s, f g = 0 := hE.2.2.2.2 s f hf hsum

/-- The realized eigenvalue subgroup $\Gamma(E) := \{g \in G \mid \exists u \in E_g,\, u \neq 0\}$
of an eigenspace family $E$. -/
@[expose] def eigenSubgroup : Subgroup G where
  carrier := { g : G | ∃ u : D, u ∈ E g ∧ u ≠ 0 }
  one_mem' := ⟨1, hE.one_mem, one_ne_zero⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨u₁, hu₁, hne₁⟩ ⟨u₂, hu₂, hne₂⟩
    exact ⟨u₁ * u₂, hE.mul_mem hu₁ hu₂, mul_ne_zero hne₁ hne₂⟩
  inv_mem' := by rintro g ⟨u, hu, hne⟩; exact ⟨u⁻¹, hE.inv_mem hu, inv_ne_zero hne⟩

/-- Carrier characterization of `PaperLib.Algebra.IsEigenspaceFamily.eigenSubgroup`. -/
lemma eigenSubgroup_def : (hE.eigenSubgroup : Set G) = { g : G | ∃ u : D, u ∈ E g ∧ u ≠ 0 } := rfl

/-- Membership characterization for `hE.eigenSubgroup` ($\Gamma(E)$). -/
@[grind =]
theorem mem_eigenSubgroup_iff {g : G} : g ∈ hE.eigenSubgroup ↔ ∃ u : D, u ∈ E g ∧ u ≠ 0 := Iff.rfl

/-- The graded eigenspace $k$-subalgebra $A_E(H) \subseteq D$ generated additively by
$\bigcup_{h \in H} E_h$ for a subgroup $H \le G$. -/
@[expose] def eigenSubalgebra (H : Subgroup G) : Subalgebra k D where
  carrier := AddSubgroup.closure { x : D | ∃ h : G, h ∈ H ∧ x ∈ E h }
  mul_mem' := by
    intro a b ha hb
    refine AddSubgroup.closure_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [add_mul]; exact AddSubgroup.add_mem _ hu hv)
      (fun u _ hu ↦ by rw [neg_mul]; exact AddSubgroup.neg_mem _ hu) ha
    rintro _ ⟨h₁, hh₁, hx₁⟩
    refine AddSubgroup.closure_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [mul_add]; exact AddSubgroup.add_mem _ hu hv)
      (fun u _ hu ↦ by rw [mul_neg]; exact AddSubgroup.neg_mem _ hu) hb
    rintro _ ⟨h₂, hh₂, hx₂⟩
    exact AddSubgroup.subset_closure ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, hE.mul_mem hx₁ hx₂⟩
  one_mem' := AddSubgroup.subset_closure ⟨1, H.one_mem, hE.one_mem⟩
  add_mem' := AddSubgroup.add_mem _
  zero_mem' := AddSubgroup.zero_mem _
  algebraMap_mem' c := AddSubgroup.subset_closure ⟨1, H.one_mem, hE.algebraMap_mem c⟩

/-- Carrier characterization of `Algebra.IsEigenspaceFamily.eigenSubalgebra`. -/
lemma eigenSubalgebra_def (H : Subgroup G) :
    (hE.eigenSubalgebra H : Set D) =
      (AddSubgroup.closure { x : D | ∃ h : G, h ∈ H ∧ x ∈ E h } : Set D) := rfl

/-- Membership characterization for `Algebra.IsEigenspaceFamily.eigenSubalgebra`. -/
@[grind =]
theorem mem_eigenSubalgebra_iff {H : Subgroup G} {x : D} :
    x ∈ hE.eigenSubalgebra H ↔ x ∈ AddSubgroup.closure { x : D | ∃ h : G, h ∈ H ∧ x ∈ E h } :=
  Iff.rfl

/-- Every homogeneous element $x \in E_h$ of weight $h \in H$ belongs to `hE.eigenSubalgebra H`. -/
lemma mem_eigenSubalgebra_of_mem {H : Subgroup G} {h : G} (hh : h ∈ H) {x : D} (hx : x ∈ E h) :
    x ∈ hE.eigenSubalgebra H := AddSubgroup.subset_closure ⟨h, hh, hx⟩

/-- Membership in $A_E(\bot)$ holds if and only if $x \in E_1$. -/
theorem mem_eigenSubalgebra_bot_iff {x : D} : x ∈ hE.eigenSubalgebra ⊥ ↔ x ∈ E 1 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hE.mem_eigenSubalgebra_of_mem (Subgroup.mem_bot.mpr rfl) hx⟩
  rw [hE.mem_eigenSubalgebra_iff] at hx
  refine AddSubgroup.closure_induction ?_ (AddSubgroup.zero_mem _)
    (fun _ _ _ _ ↦ AddSubgroup.add_mem _) (fun _ _ ↦ AddSubgroup.neg_mem _) hx
  rintro _ ⟨h, hh, hxh⟩; rwa [Subgroup.mem_bot.mp hh] at hxh

/-- For $\bot = \{1\} \le G$, the additive subgroup underlying $A_E(\bot)$ equals $E_1$. -/
@[simp, grind =]
theorem toAddSubgroup_eigenSubalgebra_bot :
    (hE.eigenSubalgebra ⊥).toSubring.toAddSubgroup = E 1 := by
  ext x; exact hE.mem_eigenSubalgebra_bot_iff

/-- The identity-weight subalgebra $A_E(\bot)$ is inversion-closed in $D$. -/
theorem isInvClosed_eigenSubalgebra_bot : (hE.eigenSubalgebra ⊥).IsInvClosed := by
  intro x hx; rw [hE.mem_eigenSubalgebra_bot_iff] at hx ⊢; simpa using hE.inv_mem hx

/-- The identity-weight subalgebra $A_E(\bot)$ is a division ring and hence left Noetherian. -/
theorem isNoetherianRing_eigenSubalgebra_bot : IsNoetherianRing (hE.eigenSubalgebra ⊥) := by
  let _ : DivisionRing (hE.eigenSubalgebra ⊥) := hE.isInvClosed_eigenSubalgebra_bot.toDivisionRing
  infer_instance

/-- Monotonicity of $H \mapsto A_E(H)$: if $H_1 \le H_2$, then $A_E(H_1) \le A_E(H_2)$. -/
theorem eigenSubalgebra_mono {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    hE.eigenSubalgebra H₁ ≤ hE.eigenSubalgebra H₂ := by
  intro x hx; rw [hE.mem_eigenSubalgebra_iff] at hx
  refine AddSubgroup.closure_induction ?_ (AddSubgroup.zero_mem _)
    (fun _ _ _ _ ↦ AddSubgroup.add_mem _) (fun _ _ ↦ AddSubgroup.neg_mem _) hx
  rintro _ ⟨g, hg, hxg⟩; exact hE.mem_eigenSubalgebra_of_mem (h hg) hxg

/-- Natural-number power grading: if $u \in E_g$, then $u^n \in E_{g^n}$ for $n \in \mathbb{N}$. -/
lemma pow_mem {g : G} {u : D} (hu : u ∈ E g) (n : ℕ) : u ^ n ∈ E (g ^ n) := by
  induction n with
  | zero => simpa using hE.one_mem
  | succ n ih => rw [pow_succ, pow_succ]; exact hE.mul_mem ih hu

/-- Integer power grading: if $u \in E_g$, then $u^z \in E_{g^z}$ for $z \in \mathbb{Z}$. -/
lemma zpow_mem {g : G} {u : D} (hu : u ∈ E g) : ∀ z : ℤ, u ^ z ∈ E (g ^ z)
  | (n : ℕ) => by simpa using hE.pow_mem hu n
  | Int.negSucc n => by rw [zpow_negSucc, zpow_negSucc]; exact hE.inv_mem (hE.pow_mem hu (n + 1))

/-- Conjugation stability of $A_E(H)$: if $u \in E_g$ and $a \in A_E(H)$, then
$u a u^{-1} \in A_E(H)$. -/
lemma conj_mem_eigenSubalgebra {H : Subgroup G} {g : G} {u : D}
    (hu : u ∈ E g) {a : D} (ha : a ∈ hE.eigenSubalgebra H) :
    u * a * u⁻¹ ∈ hE.eigenSubalgebra H := by
  rw [hE.mem_eigenSubalgebra_iff] at ha
  refine AddSubgroup.closure_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [mul_add, add_mul]; exact (hE.eigenSubalgebra H).add_mem hx hy)
    (fun x _ hx ↦ by rw [mul_neg, neg_mul]; exact (hE.eigenSubalgebra H).neg_mem hx) ha
  rintro x ⟨h, hh, hxh⟩
  have hmem : u * x * u⁻¹ ∈ E (g * h * g⁻¹) := hE.mul_mem (hE.mul_mem hu hxh) (hE.inv_mem hu)
  have hgh : g * h * g⁻¹ = h := by rw [mul_right_comm, mul_inv_cancel, one_mul]
  rw [hgh] at hmem; exact hE.mem_eigenSubalgebra_of_mem hh hmem

/-- For any subgroup $H \le G$ and nonzero element $u \in E_g \setminus \{0\}$, conjugation
$a \mapsto u a u^{-1}$ restricts to a ring automorphism of $A_E(H)$ with inverse
$a \mapsto u^{-1} a u$. -/
@[expose] def eigenSubalgebraConjEquiv (H : Subgroup G) {g : G} {u : D} (hu : u ∈ E g)
    (hne : u ≠ 0) : hE.eigenSubalgebra H ≃+* hE.eigenSubalgebra H where
  toFun a := ⟨u * a.1 * u⁻¹, hE.conj_mem_eigenSubalgebra hu a.2⟩
  invFun a := ⟨u⁻¹ * a.1 * u, by simpa using hE.conj_mem_eigenSubalgebra (hE.inv_mem hu) a.2⟩
  left_inv a := Subtype.ext (by simp [mul_assoc, inv_mul_cancel_left₀ hne, inv_mul_cancel₀ hne])
  right_inv a := Subtype.ext (by simp [mul_assoc, mul_inv_cancel_left₀ hne, mul_inv_cancel₀ hne])
  map_mul' a b := Subtype.ext (by simp [mul_assoc, inv_mul_cancel_left₀ hne])
  map_add' a b := Subtype.ext (by simp [mul_add, add_mul])

/-- Definitional unfolding of `PaperLib.Algebra.IsEigenspaceFamily.eigenSubalgebraConjEquiv`. -/
lemma eigenSubalgebraConjEquiv_def (H : Subgroup G) {g : G} {u : D} (hu : u ∈ E g) (hne : u ≠ 0) :
    (hE.eigenSubalgebraConjEquiv H hu hne : hE.eigenSubalgebra H → hE.eigenSubalgebra H) =
      fun a ↦ ⟨u * a.1 * u⁻¹, hE.conj_mem_eigenSubalgebra hu a.2⟩ := rfl

/-- Coercion evaluation of `eigenSubalgebraConjEquiv` on $a \in A_E(H)$ yields $u a u^{-1}$. -/
@[simp, grind =]
theorem coe_eigenSubalgebraConjEquiv_apply (H : Subgroup G) {g : G} {u : D}
    (hu : u ∈ E g) (hne : u ≠ 0) (a : hE.eigenSubalgebra H) :
    ((hE.eigenSubalgebraConjEquiv H hu hne a : hE.eigenSubalgebra H) : D) = u * (a : D) * u⁻¹ := rfl

/-- Coercion evaluation of `(eigenSubalgebraConjEquiv ...).symm` yields $u^{-1} a u$. -/
@[simp, grind =]
theorem coe_eigenSubalgebraConjEquiv_symm_apply (H : Subgroup G) {g : G} {u : D}
    (hu : u ∈ E g) (hne : u ≠ 0) (a : hE.eigenSubalgebra H) :
    (((hE.eigenSubalgebraConjEquiv H hu hne).symm a : hE.eigenSubalgebra H) : D) =
      u⁻¹ * (a : D) * u := rfl

/-- Conjugation by a nonzero $u \in E_g \setminus \{0\}$ is surjective on $A_E(H)$. -/
theorem eigenSubalgebraConjEquiv_surjective (H : Subgroup G) {g : G} {u : D}
    (hu : u ∈ E g) (hne : u ≠ 0) :
    Function.Surjective (hE.eigenSubalgebraConjEquiv H hu hne) :=
  (hE.eigenSubalgebraConjEquiv H hu hne).surjective

private lemma mul_mem_skewDegSubgroup_of_mem_sup_zpowers
    (H : Subgroup G) {g : G} {u : D} (hu : u ∈ E g) (hne : u ≠ 0)
    (xu : (hE.eigenSubalgebra (H ⊔ Subgroup.zpowers g))ˣ) (hxu : ((xu : _) : D) = u)
    {y : D} {w : G} (hw : y ∈ E w)
    (hw_mem : ∃ a ∈ H, ∃ b ∈ Subgroup.zpowers g, a * b = w) :
    ∃ N : ℕ, ((xu ^ N : (hE.eigenSubalgebra (H ⊔ Subgroup.zpowers g))ˣ) :
      hE.eigenSubalgebra (H ⊔ Subgroup.zpowers g)) *
      ⟨y, hE.mem_eigenSubalgebra_of_mem (Subgroup.mem_sup.mpr hw_mem) hw⟩ ∈
      SkewPolynomial.skewDegSubgroup
        (_root_.Subalgebra.inclusion (hE.eigenSubalgebra_mono le_sup_left)).toRingHom
        (xu : hE.eigenSubalgebra (H ⊔ Subgroup.zpowers g)) (2 * N + 1) := by
  let S := hE.eigenSubalgebra (H ⊔ Subgroup.zpowers g)
  let ι : hE.eigenSubalgebra H →+* S :=
    (_root_.Subalgebra.inclusion (hE.eigenSubalgebra_mono le_sup_left)).toRingHom
  rcases hw_mem with ⟨h, hh, _, ⟨z, rfl⟩, rfl⟩
  have hr : (u ^ z)⁻¹ * y ∈ E h := by
    have h1 := hE.mul_mem (hE.inv_mem (hE.zpow_mem hu z)) hw
    have h2 : (g ^ z)⁻¹ * (h * g ^ z) = h := by rw [mul_comm h (g ^ z), inv_mul_cancel_left]
    rwa [h2] at h1
  let r : hE.eigenSubalgebra H := ⟨(u ^ z)⁻¹ * y, hE.mem_eigenSubalgebra_of_mem hh hr⟩
  let N : ℕ := z.natAbs
  let m : ℕ := ((N : ℤ) + z).toNat
  refine ⟨N, ?_⟩
  have hEq : ((xu ^ N : Sˣ) : S) * ⟨y, hE.mem_eigenSubalgebra_of_mem
      (Subgroup.mul_mem_sup hh (Subgroup.zpow_mem_zpowers g z)) hw⟩ =
      (xu : S) ^ m * ι r := by
    apply Subtype.ext
    simp only [_root_.Subalgebra.coe_mul, Units.val_pow_eq_pow_val, _root_.Subalgebra.coe_pow, hxu]
    have hmz : (m : ℤ) = (N : ℤ) + z := Int.toNat_of_nonneg (by omega)
    have hpow : u ^ m * (u ^ z)⁻¹ = u ^ N := by
      rw [← zpow_natCast u m, hmz, zpow_add₀ hne, mul_inv_cancel_right₀ (zpow_ne_zero z hne),
        zpow_natCast]
    change u ^ N * y = u ^ m * ((u ^ z)⁻¹ * y)
    rw [← mul_assoc, hpow]
  rw [hEq]
  exact SkewPolynomial.pow_mul_iota_mem_skewDegSubgroup ι (xu : S) (by omega) r

omit [CommRing k] [DivisionRing D] [Algebra k D] [CommGroup G] hE in
private lemma add_mem_skewDegSubgroup_of_mem {R S : Type*} [Ring R] [Ring S]
    (ι : R →+* S) (xu : Sˣ) {a b : S} {N₁ N₂ : ℕ}
    (h₁ : ((xu ^ N₁ : Sˣ) : S) * a ∈ SkewPolynomial.skewDegSubgroup ι (xu : S) (2 * N₁ + 1))
    (h₂ : ((xu ^ N₂ : Sˣ) : S) * b ∈ SkewPolynomial.skewDegSubgroup ι (xu : S) (2 * N₂ + 1)) :
    ((xu ^ (N₁ + N₂) : Sˣ) : S) * (a + b) ∈
      SkewPolynomial.skewDegSubgroup ι (xu : S) (2 * (N₁ + N₂) + 1) := by
  have hEq : ((xu ^ (N₁ + N₂) : Sˣ) : S) * (a + b) =
      (xu : S) ^ N₂ * (((xu ^ N₁ : Sˣ) : S) * a) +
      (xu : S) ^ N₁ * (((xu ^ N₂ : Sˣ) : S) * b) := by
    simp only [Units.val_pow_eq_pow_val, mul_add, ← mul_assoc, ← pow_add, Nat.add_comm N₂ N₁]
  rw [hEq]
  exact AddSubgroup.add_mem _
    (SkewPolynomial.skewDegSubgroup_mono ι (xu : S) (by omega)
      (SkewPolynomial.pow_mul_mem_skewDegSubgroup_add ι (xu : S) N₂ (2 * N₁ + 1) h₁))
    (SkewPolynomial.skewDegSubgroup_mono ι (xu : S) (by omega)
      (SkewPolynomial.pow_mul_mem_skewDegSubgroup_add ι (xu : S) N₁ (2 * N₂ + 1) h₂))

/-- If $A_E(H)$ is left Noetherian and $g \in \Gamma(E)$, then $A_E(H \sqcup \langle g \rangle)$ is
left Noetherian. -/
theorem isNoetherianRing_eigenSubalgebra_sup_zpowers
    (H : Subgroup G) [IsNoetherianRing (hE.eigenSubalgebra H)]
    {g : G} (hg : g ∈ hE.eigenSubgroup) :
    IsNoetherianRing (hE.eigenSubalgebra (H ⊔ Subgroup.zpowers g)) := by
  -- Step 1: Exhibit a homogeneous unit `xu` in `S = A_E(H ⊔ ⟨g⟩)` realizing conjugation.
  rcases hE.mem_eigenSubgroup_iff.mp hg with ⟨u, hu, hne⟩
  let S := hE.eigenSubalgebra (H ⊔ Subgroup.zpowers g)
  let ι : hE.eigenSubalgebra H →+* S :=
    (_root_.Subalgebra.inclusion (hE.eigenSubalgebra_mono le_sup_left)).toRingHom
  have hι : ∀ r : hE.eigenSubalgebra H, (ι r : D) = (r : D) := fun _ ↦ rfl
  have hu_mem : u ∈ S :=
    hE.mem_eigenSubalgebra_of_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers g)) hu
  have hu_inv_mem : u⁻¹ ∈ S :=
    hE.mem_eigenSubalgebra_of_mem
      (Subgroup.mem_sup_right ((Subgroup.zpowers g).inv_mem (Subgroup.mem_zpowers g)))
      (hE.inv_mem hu)
  let xu : Sˣ :=
    { val := ⟨u, hu_mem⟩, inv := ⟨u⁻¹, hu_inv_mem⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ hne), inv_val := Subtype.ext (inv_mul_cancel₀ hne) }
  have hxu : ((xu : S) : D) = u := rfl
  -- Step 2: Apply the skew-unit Hilbert basis criterion using conjugation by `xu`.
  refine SkewPolynomial.isNoetherianRing_of_skewUnitSpan ι
    (hE.eigenSubalgebraConjEquiv H hu hne).toRingHom (xu : S)
    (hE.eigenSubalgebraConjEquiv_surjective H hu hne)
    (fun r ↦ ⟨0, Subtype.ext (by
      have hσr : (((hE.eigenSubalgebraConjEquiv H hu hne).toRingHom r : hE.eigenSubalgebra H) :
          D) = u * (r : D) * u⁻¹ := rfl
      rw [map_zero, _root_.Subalgebra.coe_add, ZeroMemClass.coe_zero, add_zero,
        _root_.Subalgebra.coe_mul, _root_.Subalgebra.coe_mul, hxu, hι, hι, hσr, mul_assoc,
        inv_mul_cancel₀ hne, mul_one])⟩) ?_
  -- Step 3: Show every element of `S` enters the skew-degree filtration via `xu^N`.
  intro s
  have hclosure : ∀ y (hy : y ∈ S), ∃ N : ℕ,
      ((xu ^ N : Sˣ) : S) * ⟨y, hy⟩ ∈ SkewPolynomial.skewDegSubgroup ι (xu : S) (2 * N + 1) := by
    intro y hy
    have hy' : y ∈ AddSubgroup.closure { x : D | ∃ h ∈ H ⊔ Subgroup.zpowers g, x ∈ E h } :=
      (hE.mem_eigenSubalgebra_iff (H := H ⊔ Subgroup.zpowers g)).mp hy
    refine AddSubgroup.closure_induction
      (p := fun y hy_cl ↦ ∃ N : ℕ,
        ((xu ^ N : Sˣ) : S) * ⟨y, (hE.mem_eigenSubalgebra_iff).mpr hy_cl⟩ ∈
          SkewPolynomial.skewDegSubgroup ι (xu : S) (2 * N + 1)) ?_
      ⟨0, by
        have h0 : ((xu ^ 0 : Sˣ) : S) * ⟨0, S.zero_mem⟩ = 0 := by ext; simp
        rw [h0]; exact AddSubgroup.zero_mem _⟩
      (fun a b ha hb ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦
        ⟨N₁ + N₂, add_mem_skewDegSubgroup_of_mem ι xu h₁ h₂⟩)
      (fun a ha ⟨N, hN⟩ ↦ ⟨N, by
        have haS : a ∈ S := (hE.mem_eigenSubalgebra_iff).mpr ha
        have hEq : ((xu ^ N : Sˣ) : S) * ⟨-a, S.neg_mem haS⟩ =
            -(((xu ^ N : Sˣ) : S) * ⟨a, haS⟩) := by ext; simp
        rw [hEq]; exact AddSubgroup.neg_mem _ hN⟩) hy'
    rintro y ⟨w, hw, hyw⟩
    exact hE.mul_mem_skewDegSubgroup_of_mem_sup_zpowers H hu hne xu hxu hyw
      (Subgroup.mem_sup.mp hw)
  obtain ⟨N, hN⟩ := hclosure s.1 s.2
  exact ⟨xu ^ N, 2 * N + 1, hN⟩

/-- For every finitely generated subgroup $H \le \Gamma(E)$, $A_E(H)$ is left Noetherian. -/
theorem isNoetherianRing_eigenSubalgebra_of_fg {H : Subgroup G}
    (hH : H ≤ hE.eigenSubgroup) (hFG : H.FG) :
    IsNoetherianRing (hE.eigenSubalgebra H) := by
  classical
  suffices ∀ s : Finset G, Subgroup.closure (s : Set G) ≤ hE.eigenSubgroup →
      IsNoetherianRing (hE.eigenSubalgebra (Subgroup.closure (s : Set G))) by
    obtain ⟨s, rfl⟩ := Subgroup.isMulFG_iff.mp hFG; exact this s hH
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _; rw [Finset.coe_empty, Subgroup.closure_empty]
    exact hE.isNoetherianRing_eigenSubalgebra_bot
  | insert g s _ ih =>
    intro hle
    have hg : g ∈ hE.eigenSubgroup :=
      hle (Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self g s)))
    have hs_le : Subgroup.closure (s : Set G) ≤ hE.eigenSubgroup :=
      le_trans (Subgroup.closure_mono (Finset.coe_subset.mpr (Finset.subset_insert g s))) hle
    have : IsNoetherianRing (hE.eigenSubalgebra (Subgroup.closure (s : Set G))) := ih hs_le
    have hsup : Subgroup.closure ((insert g s : Finset G) : Set G) =
        Subgroup.closure (s : Set G) ⊔ Subgroup.zpowers g := by
      rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure,
        sup_comm]
    rw [hsup]
    exact hE.isNoetherianRing_eigenSubalgebra_sup_zpowers (Subgroup.closure (s : Set G)) hg

/-- Every element $x \in A_E(H)$ decomposes as a finite sum $x = \sum_{h \in s} f(h)$ of
homogeneous components $f(h) \in E_h$ supported on $s \subseteq H$. -/
theorem exists_sum_of_mem_eigenSubalgebra {H : Subgroup G} {x : D}
    (hx : x ∈ hE.eigenSubalgebra H) :
    ∃ (s : Finset G) (f : G → D),
      (∀ h ∈ s, h ∈ H) ∧ (∀ h ∈ s, f h ∈ E h) ∧ x = ∑ h ∈ s, f h := by
  classical
  rw [hE.mem_eigenSubalgebra_iff] at hx
  refine AddSubgroup.closure_induction ?_ ⟨∅, fun _ ↦ 0, by simp, by simp, by simp⟩
    (fun a b _ _ ⟨s₁, f₁, hs₁, hf₁, ha⟩ ⟨s₂, f₂, hs₂, hf₂, hb⟩ ↦ ?_)
    (fun a _ ⟨s, f, hs, hf, ha⟩ ↦
      ⟨s, fun h ↦ -f h, hs, fun h hh ↦ AddSubgroup.neg_mem _ (hf h hh),
        by rw [ha, Finset.sum_neg_distrib]⟩) hx
  · rintro y ⟨h, hh, hyh⟩
    exact ⟨{h}, fun _ ↦ y, by simp [hh], by simp [hyh], by simp⟩
  · refine ⟨s₁ ∪ s₂, fun h ↦ (if h ∈ s₁ then f₁ h else 0) + (if h ∈ s₂ then f₂ h else 0),
      fun h hh ↦ (Finset.mem_union.mp hh).elim (hs₁ h) (hs₂ h),
      fun h _ ↦ AddSubgroup.add_mem _ (by split_ifs with h1; exacts [hf₁ h h1, zero_mem _])
        (by split_ifs with h2; exacts [hf₂ h h2, zero_mem _]), ?_⟩
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, ha, hb]

/-- Fraction separation for graded eigenspace subalgebras: if $A_E(H)$ is left Noetherian and
$u \in E_g \setminus \{0\}$ lies in $Q_L(A_E(H))$, then $g \in H$. -/
theorem mem_of_mem_leftFractionDivSubalgebra
    (H : Subgroup G) [IsNoetherianRing (hE.eigenSubalgebra H)]
    {g : G} {u : D} (hu : u ∈ E g) (hne : u ≠ 0)
    (hdiv : u ∈ (hE.eigenSubalgebra H).leftFractionDivSubalgebra) :
    g ∈ H := by
  classical
  -- Step 1: Write `u = b⁻¹ * a` with `a, b ∈ A_E(H)` and expand `b, a` into homogeneous sums.
  rcases _root_.Subalgebra.mem_leftFractionDivSubalgebra_iff.mp hdiv with ⟨a, b, hb_ne, hfrac⟩
  have hbD : (b : D) ≠ 0 := fun h ↦ hb_ne (Subtype.ext h)
  have hbu : (b : D) * u = (a : D) := by rw [hfrac, ← mul_assoc, mul_inv_cancel₀ hbD, one_mul]
  obtain ⟨s₁, f₁, hs₁, hf₁, hb_sum⟩ := hE.exists_sum_of_mem_eigenSubalgebra b.2
  obtain ⟨s₂, f₂, hs₂, hf₂, ha_sum⟩ := hE.exists_sum_of_mem_eigenSubalgebra a.2
  by_contra hg
  -- Step 2: If `g ∉ H`, the shifted support `s₁ * g` and `s₂` are disjoint, giving `b * u - a = 0`.
  have hdisj : Disjoint (s₁.image (· * g)) s₂ := by
    rw [Finset.disjoint_left]; intro w hw₁ hw₂
    rcases Finset.mem_image.mp hw₁ with ⟨h₁, hh₁, rfl⟩
    have hg_eq : g = h₁⁻¹ * (h₁ * g) := by rw [inv_mul_cancel_left]
    exact hg (hg_eq ▸ H.mul_mem (H.inv_mem (hs₁ h₁ hh₁)) (hs₂ (h₁ * g) hw₂))
  let S : Finset G := s₁.image (· * g) ∪ s₂
  let F : G → D := fun w ↦ if w ∈ s₂ then -f₂ w else f₁ (w * g⁻¹) * u
  have hF_space : ∀ w ∈ S, F w ∈ E w := by
    intro w hw; dsimp only [F]; split_ifs with hw₂
    · exact AddSubgroup.neg_mem _ (hf₂ w hw₂)
    · rcases Finset.mem_union.mp hw with hw₁ | hw₂'
      · rcases Finset.mem_image.mp hw₁ with ⟨h, hh, rfl⟩
        rw [mul_inv_cancel_right]; exact hE.mul_mem (hf₁ h hh) hu
      · exact (hw₂ hw₂').elim
  have hF_sum : ∑ w ∈ S, F w = 0 := by
    rw [Finset.sum_union hdisj]
    have hsum₁ : ∑ w ∈ s₁.image (· * g), F w = (b : D) * u := by
      rw [Finset.sum_image (fun x _ y _ hxy ↦ mul_right_cancel hxy), hb_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have h_not : h * g ∉ s₂ :=
        Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem (· * g) hh)
      simp [F, h_not, mul_inv_cancel_right]
    have hsum₂ : ∑ w ∈ s₂, F w = -(a : D) := by
      rw [ha_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun w hw ↦ by simp [F, hw]
    rw [hsum₁, hsum₂, hbu, add_neg_cancel]
  -- Step 3: Weight independence forces every `f₁ h * u = 0`, contradicting `b ≠ 0`.
  have hF_zero := hE.indep S F hF_space hF_sum
  refine hbD (hb_sum.trans (Finset.sum_eq_zero fun h hh ↦ ?_))
  have h_img : h * g ∈ s₁.image (· * g) := Finset.mem_image_of_mem (· * g) hh
  have h_not : h * g ∉ s₂ := Finset.disjoint_left.mp hdisj h_img
  have h0 : F (h * g) = 0 := hF_zero (h * g) (Finset.mem_union_left s₂ h_img)
  simp only [F, h_not, ↓reduceIte, mul_inv_cancel_right] at h0
  exact (mul_eq_zero.mp h0).resolve_right hne

/-- For subgroups $H_1, H_2 \le G$ with $H_1 \le \Gamma(E)$ and $A_E(H_1), A_E(H_2)$ left
Noetherian, $Q_L(A_E(H_1)) \le Q_L(A_E(H_2)) \iff H_1 \le H_2$. -/
theorem leftFractionDivSubalgebra_eigenSubalgebra_le_iff
    {H₁ H₂ : Subgroup G} [IsNoetherianRing (hE.eigenSubalgebra H₁)]
    [IsNoetherianRing (hE.eigenSubalgebra H₂)] (hH₁ : H₁ ≤ hE.eigenSubgroup) :
    (hE.eigenSubalgebra H₁).leftFractionDivSubalgebra ≤
      (hE.eigenSubalgebra H₂).leftFractionDivSubalgebra ↔ H₁ ≤ H₂ := by
  refine ⟨fun hle g hg₁ ↦ ?_, fun h ↦ _root_.Subalgebra.leftFractionDivSubalgebra_mono
    (hE.eigenSubalgebra_mono h)⟩
  rcases hE.mem_eigenSubgroup_iff.mp (hH₁ hg₁) with ⟨u, hu, hne⟩
  exact hE.mem_of_mem_leftFractionDivSubalgebra H₂ hu hne
    (hle ((hE.eigenSubalgebra H₁).le_leftFractionDivSubalgebra
      (hE.mem_eigenSubalgebra_of_mem hg₁ hu)))

/-- Strict fraction separation: for $H_1, H_2 \le \Gamma(E)$ with $A_E(H_1), A_E(H_2)$ left
Noetherian, $Q_L(A_E(H_1)) < Q_L(A_E(H_2)) \iff H_1 < H_2$. -/
theorem leftFractionDivSubalgebra_eigenSubalgebra_lt_iff
    {H₁ H₂ : Subgroup G} [IsNoetherianRing (hE.eigenSubalgebra H₁)]
    [IsNoetherianRing (hE.eigenSubalgebra H₂)]
    (hH₁ : H₁ ≤ hE.eigenSubgroup) (hH₂ : H₂ ≤ hE.eigenSubgroup) :
    (hE.eigenSubalgebra H₁).leftFractionDivSubalgebra <
      (hE.eigenSubalgebra H₂).leftFractionDivSubalgebra ↔ H₁ < H₂ := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge,
    hE.leftFractionDivSubalgebra_eigenSubalgebra_le_iff hH₁,
    hE.leftFractionDivSubalgebra_eigenSubalgebra_le_iff hH₂]

/-- **Bavula's Eigenvalue Theorem (Abstract Form).** If $D$ is a division $k$-algebra whose
enveloping algebra $D \otimes_k D^{\mathrm{op}}$ is left Noetherian, then for every commutative
group $G$ and every eigenspace family $E : G \to \mathrm{AddSubgroup}\; D$ over $k$, the realized
eigenvalue subgroup $\Gamma(E)$ (`hE.eigenSubgroup`) is finitely generated. -/
theorem fg_eigenSubgroup [IsNoetherianRing (D ⊗[k] Dᵐᵒᵖ)] : hE.eigenSubgroup.FG := by
  -- Step 1: By ACC on inversion-closed subalgebras, choose a maximal `Q_L(A_E(H))` with `H.FG`.
  have : WellFoundedGT {F : _root_.Subalgebra k D // F.IsInvClosed} :=
    _root_.Subalgebra.wellFoundedGT_isInvClosed_of_isNoetherianRing
  let S_div : Set {F : _root_.Subalgebra k D // F.IsInvClosed} :=
    { F | ∃ H : Subgroup G, H ≤ hE.eigenSubgroup ∧ H.FG ∧
      ∃ (_ : IsNoetherianRing (hE.eigenSubalgebra H)),
        F = ⟨(hE.eigenSubalgebra H).leftFractionDivSubalgebra,
          (hE.eigenSubalgebra H).isInvClosed_leftFractionDivSubalgebra⟩ }
  have hne_S : S_div.Nonempty :=
    ⟨_, ⊥, bot_le, Subgroup.FG.bot, hE.isNoetherianRing_eigenSubalgebra_bot, rfl⟩
  obtain ⟨_, ⟨H, hH, hFG, instH, rfl⟩, hmax⟩ := wellFounded_gt.has_min S_div hne_S
  -- Step 2: Adjoining any `g ∈ Γ(E)` preserves `H.FG` and Noetherianity, so `g ∈ H` by maximality.
  have hEq : hE.eigenSubgroup = H := by
    refine le_antisymm (fun g hg ↦ ?_) hH
    let H' := H ⊔ Subgroup.zpowers g
    have : IsNoetherianRing (hE.eigenSubalgebra H') :=
      hE.isNoetherianRing_eigenSubalgebra_sup_zpowers H hg
    let F' : {F : _root_.Subalgebra k D // F.IsInvClosed} :=
      ⟨(hE.eigenSubalgebra H').leftFractionDivSubalgebra,
        (hE.eigenSubalgebra H').isInvClosed_leftFractionDivSubalgebra⟩
    have hFG_g : (Subgroup.zpowers g).FG :=
      Subgroup.isMulFG_iff.mpr ⟨{g}, by simp [Subgroup.zpowers_eq_closure]⟩
    have hF'_mem : F' ∈ S_div :=
      ⟨H', sup_le hH (Subgroup.zpowers_le.mpr hg), hFG.sup hFG_g, inferInstance, rfl⟩
    have hle : (⟨(hE.eigenSubalgebra H).leftFractionDivSubalgebra,
        (hE.eigenSubalgebra H).isInvClosed_leftFractionDivSubalgebra⟩ :
        {F : _root_.Subalgebra k D // F.IsInvClosed}) ≤ F' :=
      _root_.Subalgebra.leftFractionDivSubalgebra_mono (hE.eigenSubalgebra_mono le_sup_left)
    have hF_eq : F'.1 ≤ (hE.eigenSubalgebra H).leftFractionDivSubalgebra :=
      le_of_eq (congr_arg Subtype.val (eq_of_le_of_not_lt' hle (hmax F' hF'_mem)))
    rcases hE.mem_eigenSubgroup_iff.mp hg with ⟨u, hu, hne⟩
    have hu_H' : u ∈ hE.eigenSubalgebra H' :=
      hE.mem_eigenSubalgebra_of_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers g)) hu
    exact hE.mem_of_mem_leftFractionDivSubalgebra H hu hne
      (hF_eq ((hE.eigenSubalgebra H').le_leftFractionDivSubalgebra hu_H'))
  rwa [hEq]

end IsEigenspaceFamily

end AbstractEigenspaceFamily

/-- On $D = \mathbb{Q}$ and $G = \mathbb{Q}^\times$, the identically trivial family $g \mapsto \bot$
fails `PaperLib.Algebra.IsEigenspaceFamily` because $1 \notin \bot$. -/
theorem not_isEigenspaceFamily_bot_rat :
    ¬ IsEigenspaceFamily ℚ (fun _ : ℚˣ ↦ (⊥ : AddSubgroup ℚ)) :=
  fun h ↦ one_ne_zero (AddSubgroup.mem_bot.mp h.one_mem)

/-- Negative non-tautology witness for `PaperLib.Algebra.IsEigenspaceFamily` on nontrivial
carriers. -/
theorem exists_not_isEigenspaceFamily :
    ∃ (k D G : Type) (_ : Field k) (_ : DivisionRing D) (_ : Algebra k D)
      (_ : CommGroup G) (_ : Nontrivial G) (E : G → AddSubgroup D), ¬ IsEigenspaceFamily k E :=
  ⟨ℚ, ℚ, ℚˣ, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨⟨1, -1, by decide⟩⟩, fun _ ↦ ⊥, not_isEigenspaceFamily_bot_rat⟩

end Algebra

private lemma eq_zero_of_sum_eigenspace_eq_zero {k D ι : Type*}
    [Field k] [DivisionRing D] [Algebra k D]
    (L : Module.End k D) {w : ι → k} (hw : Function.Injective w) :
    ∀ (s : Finset ι) (f : ι → D),
      (∀ i ∈ s, L (f i) = w i • f i) → ∑ i ∈ s, f i = 0 → ∀ i ∈ s, f i = 0 :=
  fun s f hf hsum ↦
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero (L.eigenspace ∘ w)).mp
      (L.eigenspaces_iSupIndep.comp hw) s f (fun i hi ↦ Module.End.mem_eigenspace_iff.mpr (hf i hi))
      hsum

namespace AlgHom

section EndomorphismEigenspaces

variable {k D : Type*} [Field k] [DivisionRing D] [Algebra k D]

/-- For a $k$-algebra endomorphism $\tau : D \to_k D$ and $\mu \in k^\times$,
`PaperLib.AlgHom.unitEigenspace τ μ` is $E_\tau(\mu) = \{x \in D \mid \tau(x) = \mu \cdot x\}$,
defined via `Module.End.eigenspace`. -/
@[expose] def unitEigenspace (τ : D →ₐ[k] D) (μ : kˣ) : AddSubgroup D :=
  (Module.End.eigenspace τ.toLinearMap (μ : k)).toAddSubgroup

/-- Definitional unfolding of `PaperLib.AlgHom.unitEigenspace`. -/
lemma unitEigenspace_def (τ : D →ₐ[k] D) (μ : kˣ) :
    unitEigenspace τ μ = (Module.End.eigenspace τ.toLinearMap (μ : k)).toAddSubgroup := rfl

/-- Membership characterization for `PaperLib.AlgHom.unitEigenspace` ($E_\tau(\mu)$). -/
@[simp, grind =]
theorem mem_unitEigenspace_iff {τ : D →ₐ[k] D} {μ : kˣ} {x : D} :
    x ∈ unitEigenspace τ μ ↔ τ x = (μ : k) • x := Module.End.mem_eigenspace_iff

/-- For any $k$-algebra endomorphism $\tau : D \to_k D$ of a division $k$-algebra over a field $k$,
`unitEigenspace τ` is an eigenspace family (`PaperLib.Algebra.IsEigenspaceFamily`) indexed by
$k^\times$. -/
theorem isEigenspaceFamily_unitEigenspace (τ : D →ₐ[k] D) :
    Algebra.IsEigenspaceFamily k (unitEigenspace τ) := by
  refine ⟨by simp, ?_, ?_, fun c ↦ by simp, fun s f hf hsum ↦
    eq_zero_of_sum_eigenspace_eq_zero τ.toLinearMap Units.val_injective s f
      (fun μ hμ ↦ mem_unitEigenspace_iff.mp (hf μ hμ)) hsum⟩
  · intro μ₁ μ₂ x y hx hy; rw [mem_unitEigenspace_iff] at hx hy ⊢
    rw [map_mul, hx, hy, _root_.Algebra.smul_mul_assoc, _root_.Algebra.mul_smul_comm, ← smul_assoc,
      smul_eq_mul, Units.val_mul]
  · intro μ x hx; rw [mem_unitEigenspace_iff] at hx ⊢
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have h1 : τ x * τ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
      have h2 : τ x * ((↑μ⁻¹ : k) • x⁻¹) = 1 := by
        rw [hx, _root_.Algebra.smul_mul_assoc, _root_.Algebra.mul_smul_comm, ← smul_assoc,
          smul_eq_mul, Units.mul_inv, mul_inv_cancel₀ hx0, one_smul]
      exact mul_left_cancel₀ (by rwa [ne_eq, map_eq_zero_iff τ τ.toRingHom.injective])
        (h1.trans h2.symm)

/-- The multiplicative subgroup
$\mathcal{E}(\tau) := \{\mu \in k^\times \mid \exists u \neq 0,\, \tau(u) = \mu \cdot u\}$
of eigenvalues in $k^\times$ of $\tau : D \to_k D$. -/
@[expose] def eigenvalueSubgroup (τ : D →ₐ[k] D) : Subgroup kˣ where
  carrier := { μ : kˣ | ∃ u : D, u ≠ 0 ∧ τ u = (μ : k) • u }
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro μ₁ μ₂ ⟨u₁, hne₁, hu₁⟩ ⟨u₂, hne₂, hu₂⟩
    exact ⟨u₁ * u₂, mul_ne_zero hne₁ hne₂, mem_unitEigenspace_iff.mp
      ((isEigenspaceFamily_unitEigenspace τ).mul_mem
        (mem_unitEigenspace_iff.mpr hu₁) (mem_unitEigenspace_iff.mpr hu₂))⟩
  inv_mem' := by
    rintro μ ⟨u, hne, hu⟩
    exact ⟨u⁻¹, inv_ne_zero hne, mem_unitEigenspace_iff.mp
      ((isEigenspaceFamily_unitEigenspace τ).inv_mem (mem_unitEigenspace_iff.mpr hu))⟩

/-- Carrier characterization of `PaperLib.AlgHom.eigenvalueSubgroup`. -/
lemma eigenvalueSubgroup_def (τ : D →ₐ[k] D) :
    (eigenvalueSubgroup τ : Set kˣ) = { μ : kˣ | ∃ u : D, u ≠ 0 ∧ τ u = (μ : k) • u } := rfl

/-- Membership characterization for `PaperLib.AlgHom.eigenvalueSubgroup` ($\mathcal{E}(\tau)$). -/
@[grind =]
theorem mem_eigenvalueSubgroup_iff {τ : D →ₐ[k] D} {μ : kˣ} :
    μ ∈ eigenvalueSubgroup τ ↔ ∃ u : D, u ≠ 0 ∧ τ u = (μ : k) • u := Iff.rfl

/-- Bridge to `Module.End.HasEigenvalue`: $\mu \in \mathcal{E}(\tau)$ iff $(\mu : k)$ is an
eigenvalue of $\tau$. -/
theorem mem_eigenvalueSubgroup_iff_hasEigenvalue {τ : D →ₐ[k] D} {μ : kˣ} :
    μ ∈ eigenvalueSubgroup τ ↔ Module.End.HasEigenvalue τ.toLinearMap (μ : k) := by
  rw [mem_eigenvalueSubgroup_iff, Module.End.hasEigenvalue_iff]
  simp only [Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff, _root_.AlgHom.toLinearMap_apply]
  exact ⟨fun ⟨u, hne, hu⟩ ↦ ⟨u, hu, hne⟩, fun ⟨u, hu, hne⟩ ↦ ⟨u, hne, hu⟩⟩

/-- The realized eigenvalue subgroup of `unitEigenspace τ` equals `eigenvalueSubgroup τ`. -/
@[simp, grind =]
theorem eigenSubgroup_unitEigenspace_eq (τ : D →ₐ[k] D) :
    (isEigenspaceFamily_unitEigenspace τ).eigenSubgroup = eigenvalueSubgroup τ := by
  ext μ
  simp [Algebra.IsEigenspaceFamily.mem_eigenSubgroup_iff, mem_eigenvalueSubgroup_iff, and_comm]

/-- **Bavula's Eigenvalue Theorem for Algebra Endomorphisms.** If $D \otimes_k D^{\mathrm{op}}$ is
left Noetherian, then for every $k$-algebra endomorphism $\tau : D \to_k D$, its eigenvalue subgroup
$\mathcal{E}(\tau)$ (`eigenvalueSubgroup τ`) in $k^\times$ is finitely generated. -/
theorem fg_eigenvalueSubgroup [IsNoetherianRing (D ⊗[k] Dᵐᵒᵖ)] (τ : D →ₐ[k] D) :
    (eigenvalueSubgroup τ).FG := by
  rw [← eigenSubgroup_unitEigenspace_eq τ]
  exact (isEigenspaceFamily_unitEigenspace τ).fg_eigenSubgroup

end EndomorphismEigenspaces

end AlgHom

/-- Positive non-vacuity witness for `PaperLib.Algebra.IsEigenspaceFamily`: on $\mathbb{Q}(X)$, the
$\mathbb{Q}$-algebra involution $X \mapsto -X$ furnishes a nontrivial eigenspace family indexed by
$\mathbb{Q}^\times$ admitting the nonzero eigenvector $X$ of nontrivial weight $-1 \neq 1$. -/
theorem Algebra.exists_isEigenspaceFamily :
    ∃ (k D G : Type) (_ : Field k) (_ : DivisionRing D) (_ : _root_.Algebra k D)
      (_ : CommGroup G) (_ : Nontrivial G) (E : G → AddSubgroup D)
      (g : G) (_ : g ≠ 1) (u : D) (_ : u ≠ 0) (_ : u ∈ E g),
      Algebra.IsEigenspaceFamily k E := by
  let f₀ : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ := Polynomial.aeval (-Polynomial.X : Polynomial ℚ)
  have hf₀ : f₀.comp f₀ = _root_.AlgHom.id ℚ (Polynomial ℚ) := by ext; simp [f₀]
  have hsub : nonZeroDivisors (Polynomial ℚ) ≤
      Submonoid.comap f₀.toRingHom (nonZeroDivisors (Polynomial ℚ)) := fun y hy ↦ by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]; intro h0
    apply nonZeroDivisors.ne_zero hy
    have hy' : (f₀.comp f₀) y = y := DFunLike.congr_fun hf₀ y
    have h0' : f₀ y = 0 := h0
    rw [← hy', _root_.AlgHom.comp_apply, h0', map_zero]
  let f : FractionRing (Polynomial ℚ) →+* FractionRing (Polynomial ℚ) :=
    IsLocalization.map (FractionRing (Polynomial ℚ)) f₀.toRingHom hsub
  let τ : FractionRing (Polynomial ℚ) →ₐ[ℚ] FractionRing (Polynomial ℚ) :=
    { toRingHom := f
      commutes' := fun q ↦ by
        rw [RingHom.toFun_eq_coe,
          IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) (FractionRing (Polynomial ℚ)),
          IsLocalization.map_eq hsub (algebraMap ℚ (Polynomial ℚ) q)]
        simp [f₀] }
  refine ⟨ℚ, FractionRing (Polynomial ℚ), ℚˣ, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨⟨1, -1, by decide⟩⟩, AlgHom.unitEigenspace τ, -1, by decide,
    algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) Polynomial.X, ?_, ?_,
    AlgHom.isEigenspaceFamily_unitEigenspace τ⟩
  · intro hX
    exact Polynomial.X_ne_zero ((IsFractionRing.injective (Polynomial ℚ)
      (FractionRing (Polynomial ℚ))) (hX.trans (map_zero _).symm))
  · rw [AlgHom.mem_unitEigenspace_iff]; simp [τ, f, f₀]

namespace LinearMap

section DerivationEigenspaces

variable {k D : Type*} [Field k] [DivisionRing D] [Algebra k D]

/-- For a $k$-linear map $\delta : D \to_k D$ and $g \in \mathrm{Multiplicative}\; k$,
`PaperLib.LinearMap.mulEigenspace δ g` is
$E_\delta(g) = \{x \in D \mid \delta(x) = \mathrm{toAdd}(g) \cdot x\}$, defined via
`Module.End.eigenspace`. -/
@[expose] def mulEigenspace (δ : D →ₗ[k] D) (g : Multiplicative k) : AddSubgroup D :=
  (Module.End.eigenspace δ (Multiplicative.toAdd g)).toAddSubgroup

/-- Definitional unfolding of `PaperLib.LinearMap.mulEigenspace`. -/
lemma mulEigenspace_def (δ : D →ₗ[k] D) (g : Multiplicative k) :
    mulEigenspace δ g = (Module.End.eigenspace δ (Multiplicative.toAdd g)).toAddSubgroup := rfl

/-- Membership characterization for `PaperLib.LinearMap.mulEigenspace` ($E_\delta(g)$). -/
@[simp, grind =]
theorem mem_mulEigenspace_iff {δ : D →ₗ[k] D} {g : Multiplicative k} {x : D} :
    x ∈ mulEigenspace δ g ↔ δ x = Multiplicative.toAdd g • x := Module.End.mem_eigenspace_iff

/-- For any $k$-linear derivation $\delta : D \to_k D$ of a division $k$-algebra over a field $k$,
`mulEigenspace δ` is an eigenspace family (`PaperLib.Algebra.IsEigenspaceFamily`) indexed by
`Multiplicative k`. -/
theorem isEigenspaceFamily_mulEigenspace (δ : D →ₗ[k] D)
    (hδ : SkewPolynomial.IsSkewDerivation (RingHom.id D) δ.toAddMonoidHom) :
    Algebra.IsEigenspaceFamily k (mulEigenspace δ) := by
  have h1_zero : δ 1 = 0 := hδ.map_one
  refine ⟨by simp [h1_zero], ?_, ?_, ?_, fun s f hf hsum ↦
    eq_zero_of_sum_eigenspace_eq_zero δ Multiplicative.toAdd.injective s f
      (fun g hg ↦ mem_mulEigenspace_iff.mp (hf g hg)) hsum⟩
  · intro g₁ g₂ x y hx hy; rw [mem_mulEigenspace_iff] at hx hy ⊢
    have hleib : δ (x * y) = x * δ y + δ x * y :=
      by simpa using (SkewPolynomial.isSkewDerivation_iff _ _).mp hδ x y
    rw [hleib, hx, hy, toAdd_mul, _root_.Algebra.smul_mul_assoc, _root_.Algebra.mul_smul_comm,
      add_smul, add_comm]
  · intro g x hx; rw [mem_mulEigenspace_iff] at hx ⊢
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have h_one : δ (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ hx0, h1_zero]
      have hleib : δ (x * x⁻¹) = x * δ x⁻¹ + δ x * x⁻¹ :=
        by simpa using (SkewPolynomial.isSkewDerivation_iff _ _).mp hδ x x⁻¹
      rw [hleib, hx, _root_.Algebra.smul_mul_assoc, mul_inv_cancel₀ hx0, _root_.Algebra.smul_def,
        mul_one] at h_one
      have h1 : x * δ x⁻¹ = -algebraMap k D (Multiplicative.toAdd g) :=
        eq_neg_of_add_eq_zero_left h_one
      have h2 : x * (Multiplicative.toAdd g⁻¹ • x⁻¹) =
          -algebraMap k D (Multiplicative.toAdd g) := by
        rw [toAdd_inv, _root_.Algebra.mul_smul_comm, mul_inv_cancel₀ hx0, neg_smul,
          _root_.Algebra.smul_def, mul_one]
      exact mul_left_cancel₀ hx0 (h1.trans h2.symm)
  · intro c
    rw [mem_mulEigenspace_iff, toAdd_one, _root_.Algebra.algebraMap_eq_smul_one, map_smul,
      h1_zero, smul_zero, zero_smul]

/-- For a $k$-linear derivation $\delta : D \to_k D$,
`PaperLib.LinearMap.derivationEigenvalueAddSubgroup δ hδ` is the additive subgroup
$\mathcal{E}(\delta) := \{\lambda \in k \mid \exists u \neq 0,\, \delta(u) = \lambda \cdot u\}$. -/
@[expose] def derivationEigenvalueAddSubgroup (δ : D →ₗ[k] D)
    (hδ : SkewPolynomial.IsSkewDerivation (RingHom.id D) δ.toAddMonoidHom) : AddSubgroup k where
  carrier := { μ : k | ∃ u : D, u ≠ 0 ∧ δ u = μ • u }
  zero_mem' := ⟨1, one_ne_zero, by simpa using hδ.map_one⟩
  add_mem' := by
    rintro μ₁ μ₂ ⟨u₁, hne₁, hu₁⟩ ⟨u₂, hne₂, hu₂⟩
    exact ⟨u₁ * u₂, mul_ne_zero hne₁ hne₂, by
      simpa using mem_mulEigenspace_iff.mp ((isEigenspaceFamily_mulEigenspace δ hδ).mul_mem
        (g := Multiplicative.ofAdd μ₁) (h := Multiplicative.ofAdd μ₂)
        (mem_mulEigenspace_iff.mpr hu₁) (mem_mulEigenspace_iff.mpr hu₂))⟩
  neg_mem' := by
    rintro μ ⟨u, hne, hu⟩
    exact ⟨u⁻¹, inv_ne_zero hne, by
      simpa using mem_mulEigenspace_iff.mp ((isEigenspaceFamily_mulEigenspace δ hδ).inv_mem
        (g := Multiplicative.ofAdd μ) (mem_mulEigenspace_iff.mpr hu))⟩

/-- Carrier characterization of `PaperLib.LinearMap.derivationEigenvalueAddSubgroup`. -/
lemma derivationEigenvalueAddSubgroup_def (δ : D →ₗ[k] D)
    (hδ : SkewPolynomial.IsSkewDerivation (RingHom.id D) δ.toAddMonoidHom) :
    (derivationEigenvalueAddSubgroup δ hδ : Set k) =
      { μ : k | ∃ u : D, u ≠ 0 ∧ δ u = μ • u } := rfl

/-- Membership characterization for `PaperLib.LinearMap.derivationEigenvalueAddSubgroup`. -/
@[grind =]
theorem mem_derivationEigenvalueAddSubgroup_iff {δ : D →ₗ[k] D}
    {hδ : SkewPolynomial.IsSkewDerivation (RingHom.id D) δ.toAddMonoidHom} {μ : k} :
    μ ∈ derivationEigenvalueAddSubgroup δ hδ ↔ ∃ u : D, u ≠ 0 ∧ δ u = μ • u := Iff.rfl

/-- Bridge to `Module.End.HasEigenvalue`: $\mu \in \mathcal{E}(\delta)$ iff $\mu$ is an eigenvalue
of $\delta$. -/
theorem mem_derivationEigenvalueAddSubgroup_iff_hasEigenvalue {δ : D →ₗ[k] D}
    {hδ : SkewPolynomial.IsSkewDerivation (RingHom.id D) δ.toAddMonoidHom} {μ : k} :
    μ ∈ derivationEigenvalueAddSubgroup δ hδ ↔ Module.End.HasEigenvalue δ μ := by
  rw [mem_derivationEigenvalueAddSubgroup_iff, Module.End.hasEigenvalue_iff]
  simp only [Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff]
  exact ⟨fun ⟨u, hne, hu⟩ ↦ ⟨u, hu, hne⟩, fun ⟨u, hu, hne⟩ ↦ ⟨u, hne, hu⟩⟩

/-- Under `AddSubgroup.toSubgroup`, $\mathcal{E}(\delta)$ corresponds to the realized eigenvalue
subgroup of `mulEigenspace δ` in `Multiplicative k`. -/
@[simp, grind =]
theorem toSubgroup_derivationEigenvalueAddSubgroup_eq (δ : D →ₗ[k] D)
    (hδ : SkewPolynomial.IsSkewDerivation (RingHom.id D) δ.toAddMonoidHom) :
    AddSubgroup.toSubgroup (derivationEigenvalueAddSubgroup δ hδ) =
      (isEigenspaceFamily_mulEigenspace δ hδ).eigenSubgroup := by
  ext g
  simp [Algebra.IsEigenspaceFamily.mem_eigenSubgroup_iff, mem_derivationEigenvalueAddSubgroup_iff,
    and_comm]

/-- **Bavula's Eigenvalue Theorem for Derivations.** If $D \otimes_k D^{\mathrm{op}}$ is left
Noetherian, then for every $k$-linear derivation $\delta : D \to_k D$, its additive eigenvalue
subgroup $\mathcal{E}(\delta)$ (`derivationEigenvalueAddSubgroup δ hδ`) in $k$ is finitely
generated. -/
theorem fg_derivationEigenvalueAddSubgroup [IsNoetherianRing (D ⊗[k] Dᵐᵒᵖ)]
    (δ : D →ₗ[k] D) (hδ : SkewPolynomial.IsSkewDerivation (RingHom.id D) δ.toAddMonoidHom) :
    (derivationEigenvalueAddSubgroup δ hδ).FG := by
  rw [AddSubgroup.fg_iff_mul_fg, toSubgroup_derivationEigenvalueAddSubgroup_eq δ hδ]
  exact (isEigenspaceFamily_mulEigenspace δ hδ).fg_eigenSubgroup

end DerivationEigenspaces

end LinearMap

/-- **Bavula's Eigenvalue Theorem for Bundled `TauCeti.SigmaDerivation`s.** For any bundled
$k$-linear derivation `δ : TauCeti.SigmaDerivation (AlgHom.id k D)` on a division $k$-algebra $D$
with left Noetherian $D \otimes_k D^{\mathrm{op}}$, its additive eigenvalue subgroup in $k$ is
finitely generated. -/
theorem SigmaDerivation.fg_derivationEigenvalueAddSubgroup
    {k D : Type*} [Field k] [DivisionRing D] [Algebra k D] [IsNoetherianRing (D ⊗[k] Dᵐᵒᵖ)]
    (δ : TauCeti.SigmaDerivation (_root_.AlgHom.id k D)) :
    (LinearMap.derivationEigenvalueAddSubgroup δ.toLinearMap δ.isSkewDerivation).FG :=
  LinearMap.fg_derivationEigenvalueAddSubgroup δ.toLinearMap δ.isSkewDerivation

namespace Subalgebra.IsIteratedSkewPoly

section IteratedSkewPolyCorollaries

variable {k D : Type*} [Field k] [DivisionRing D] [Algebra k D]
  {A : _root_.Subalgebra k D} (hA : A.IsIteratedSkewPoly)
  (hfrac : ∀ d : D, ∃ a b : A, b ≠ 0 ∧ d = (b : D)⁻¹ * (a : D))
include hA hfrac

/-- Over a division $k$-algebra $D$ generated as left fractions by an iterated skew polynomial
$k$-subalgebra $A \subseteq D$, every eigenspace family $E : G \to \mathrm{AddSubgroup}\; D$ has a
finitely generated realized eigenvalue subgroup $\Gamma(E)$. -/
theorem fg_eigenSubgroup {G : Type*} [CommGroup G] {E : G → AddSubgroup D}
    (hE : Algebra.IsEigenspaceFamily k E) : hE.eigenSubgroup.FG := by
  have : IsNoetherianRing (D ⊗[k] Dᵐᵒᵖ) := isNoetherianRing_enveloping hA hfrac
  exact hE.fg_eigenSubgroup

/-- Over a division $k$-algebra $D$ generated as left fractions by an iterated skew polynomial
$k$-subalgebra $A \subseteq D$, every $k$-algebra endomorphism $\tau : D \to_k D$ has a finitely
generated eigenvalue subgroup $\mathcal{E}(\tau) \le k^\times$. -/
theorem fg_eigenvalueSubgroup (τ : D →ₐ[k] D) : (AlgHom.eigenvalueSubgroup τ).FG := by
  have : IsNoetherianRing (D ⊗[k] Dᵐᵒᵖ) := isNoetherianRing_enveloping hA hfrac
  exact AlgHom.fg_eigenvalueSubgroup τ

/-- Over a division $k$-algebra $D$ generated as left fractions by an iterated skew polynomial
$k$-subalgebra $A \subseteq D$, every $k$-linear derivation $\delta : D \to_k D$ has a finitely
generated additive eigenvalue subgroup $\mathcal{E}(\delta) \le (k, +)$. -/
theorem fg_derivationEigenvalueAddSubgroup (δ : D →ₗ[k] D)
    (hδ : SkewPolynomial.IsSkewDerivation (RingHom.id D) δ.toAddMonoidHom) :
    (LinearMap.derivationEigenvalueAddSubgroup δ hδ).FG := by
  have : IsNoetherianRing (D ⊗[k] Dᵐᵒᵖ) := isNoetherianRing_enveloping hA hfrac
  exact LinearMap.fg_derivationEigenvalueAddSubgroup δ hδ

end IteratedSkewPolyCorollaries

end Subalgebra.IsIteratedSkewPoly

end PaperLib
