module

public import PaperLib.Algebra.YangBaxter.LeftQuasigroup
import Mathlib.Tactic.Basic

/-!
# Set-Theoretic Reflections, Guitar Maps, and $k$-Derived Solutions

This module formalizes set-theoretic solutions of the right reflection equation with respect to a
map $r : X \times X \to X \times X$, the Lebed--Vendramin $k$-guitar map
$J^k(a, b) = (\rho_{k(b)}(a), b)$ and $k$-derived solution $r^{(k)} = J^k \circ r \circ (J^k)^{-1}$,
the explicit Drinfeld-twist verification that $J^k$ twists $r$ into a new Yang--Baxter solution
$r^{(k)}$, iterated reflection twists and their composition criterion, permutation solutions and
their right-derived solutions and reflections, and nontrivial separation witnesses.

## Main declarations

- `YangBaxter.mapK2`, `YangBaxter.IsReflection`, `YangBaxter.isReflection_iff_components`,
  `YangBaxter.isReflection_id`: the right reflection equation $k_2 r k_2 r = r k_2 r k_2$ and its
  component characterization.
- `YangBaxter.IsLeftRightNondegenerate.isRightNondegenerate`,
  `YangBaxter.isYBESolution_iff_components`: right non-degeneracy transfer and componentwise
  Yang--Baxter equations.
- `YangBaxter.guitarMap`, `YangBaxter.guitarMapEquiv`, `YangBaxter.kDerived`,
  `YangBaxter.kDerived_apply`, `YangBaxter.rightDerivedSol`, `YangBaxter.rightDerivedSol_apply`:
  the $k$-guitar map $J^k$, the $k$-derived solution $r^{(k)}$, and the right-derived solution $r'$.
- `YangBaxter.guitarPhi`, `YangBaxter.guitarPsi`, `YangBaxter.bijective_guitarPhi`,
  `YangBaxter.bijective_guitarPsi`, `YangBaxter.guitarMap_dt1`, `YangBaxter.guitarMap_dt2`,
  `YangBaxter.guitarMap_dt3`, `YangBaxter.isYBESolution_kDerived`,
  `YangBaxter.isRightNondegenerate_kDerived`, `YangBaxter.injective_ybeLeft_kDerived`,
  `YangBaxter.bijective_ybeLeft_kDerived_of_finite`,
  `YangBaxter.isNondegenerateYBESolution_kDerived_of_finite`:
  the explicit Drinfeld-twist triple $(J^k, \Phi, \Psi)$ and preservation of Yang--Baxter and
  non-degenerate solutions under $k$-derivation.
- `YangBaxter.iteratedRightComp`, `YangBaxter.kDerived_kDerived_apply`,
  `YangBaxter.kDerived_kDerived_eq_kDerived_iff`, `YangBaxter.kDerived_kDerived_eq_self_iff`,
  `YangBaxter.rightDerivedSol_kDerived`: explicit formula and composition criterion for iterated
  reflection twists $(r^{(k)})^{(h)}$.
- `YangBaxter.permSol`, `YangBaxter.bijective_permSol`,
  `YangBaxter.isRightNondegenerate_permSol`, `YangBaxter.isNondegenerateYBESolution_permSol`,
  `YangBaxter.rightDerivedSol_permSol`, `YangBaxter.isReflection_permSol_one_iff`:
  permutation solutions $(a, b) \mapsto (\lambda(b), \rho(a))$, their right-derived solutions, and
  the commutation criterion for reflections when $\rho = 1$.
- `YangBaxter.exists_nontrivial_isReflection`, `YangBaxter.exists_nontrivial_not_isReflection`:
  positive and negative nontrivial separation witnesses for `YangBaxter.IsReflection`.
-/

@[expose] public section

namespace YangBaxter

/-! ### Section 1: Set-Theoretic Reflection Equation and Right Non-Degeneracy -/

section ReflectionEquation

variable {X : Type*}

/-- For $k : X \to X$, `YangBaxter.mapK2 k` is $\mathrm{id}_X \times k : X \times X \to X \times X$,
acting as $k$ on the second coordinate and fixing the first coordinate. -/
def mapK2 (k : X → X) (p : X × X) : X × X :=
  (p.1, k p.2)

/-- Definitional equality for `YangBaxter.mapK2`. -/
lemma mapK2_def (k : X → X) (p : X × X) :
    mapK2 k p = (p.1, k p.2) :=
  rfl

/-- Evaluation of `YangBaxter.mapK2` on a pair $(a, b) \in X \times X$. -/
@[simp, grind =]
lemma mapK2_apply (k : X → X) (a b : X) :
    mapK2 k (a, b) = (a, k b) :=
  rfl

/-- A map $k : X \to X$ satisfies the right reflection equation with respect to
$r : X \times X \to X \times X$ if $k_2 \circ r \circ k_2 \circ r = r \circ k_2 \circ r \circ k_2$,
where $k_2 = \mathrm{id}_X \times k$. -/
def IsReflection (r : X × X → X × X) (k : X → X) : Prop :=
  mapK2 k ∘ r ∘ mapK2 k ∘ r = r ∘ mapK2 k ∘ r ∘ mapK2 k

/-- Definitional equality for `YangBaxter.IsReflection`. -/
lemma isReflection_def (r : X × X → X × X) (k : X → X) :
    IsReflection r k = (mapK2 k ∘ r ∘ mapK2 k ∘ r = r ∘ mapK2 k ∘ r ∘ mapK2 k) :=
  rfl

/-- Unfolding equivalence for `YangBaxter.IsReflection`. -/
@[simp, grind =]
lemma isReflection_iff (r : X × X → X × X) (k : X → X) :
    IsReflection r k ↔ mapK2 k ∘ r ∘ mapK2 k ∘ r = r ∘ mapK2 k ∘ r ∘ mapK2 k :=
  Iff.rfl

/-- Pointwise characterization of `YangBaxter.IsReflection` on pairs in $X \times X$. -/
theorem isReflection_iff_forall (r : X × X → X × X) (k : X → X) :
    IsReflection r k ↔
      ∀ a b : X, mapK2 k (r (mapK2 k (r (a, b)))) = r (mapK2 k (r (mapK2 k (a, b)))) :=
  ⟨fun h a b ↦ congr_fun h (a, b), fun h ↦ funext fun ⟨a, b⟩ ↦ h a b⟩

/-- Component characterization of `YangBaxter.IsReflection` in terms of `YangBaxter.ybeLeft` and
`YangBaxter.ybeRight`. -/
theorem isReflection_iff_components (r : X × X → X × X) (k : X → X) :
    IsReflection r k ↔
      ∀ a b : X,
        ybeLeft r (ybeLeft r a b) (k (ybeRight r b a)) =
          ybeLeft r (ybeLeft r a (k b)) (k (ybeRight r (k b) a)) ∧
        k (ybeRight r (k (ybeRight r b a)) (ybeLeft r a b)) =
          ybeRight r (k (ybeRight r (k b) a)) (ybeLeft r a (k b)) := by
  rw [isReflection_iff_forall]
  refine forall₂_congr fun a b ↦ ?_
  simp only [mapK2_def, Prod.ext_iff, ybeLeft_apply, ybeRight_apply]

/-- The identity map is a reflection for every map $r : X \times X \to X \times X$. -/
theorem isReflection_id (r : X × X → X × X) : IsReflection r id :=
  (isReflection_iff_forall r id).mpr fun _ _ ↦ rfl

/-- Every left-right non-degenerate map is right non-degenerate. -/
theorem IsLeftRightNondegenerate.isRightNondegenerate {r : X × X → X × X}
    (h : IsLeftRightNondegenerate r) : IsRightNondegenerate r :=
  h.2

/-- Component characterization of `YangBaxter.IsYBESolution` in terms of `YangBaxter.ybeLeft` and
`YangBaxter.ybeRight`. -/
theorem isYBESolution_iff_components (r : X × X → X × X) :
    IsYBESolution r ↔
      ∀ a b c : X,
        ybeLeft r (ybeLeft r a b) (ybeLeft r (ybeRight r b a) c) =
          ybeLeft r a (ybeLeft r b c) ∧
        ybeRight r (ybeLeft r (ybeRight r b a) c) (ybeLeft r a b) =
          ybeLeft r (ybeRight r (ybeLeft r b c) a) (ybeRight r c b) ∧
        ybeRight r c (ybeRight r b a) =
          ybeRight r (ybeRight r c b) (ybeRight r (ybeLeft r b c) a) := by
  rw [isYBESolution_iff_forall]
  refine forall₃_congr fun a b c ↦ ?_
  simp only [map12_apply, map23_apply, ybeLeft_apply, ybeRight_apply, Prod.mk.injEq]

end ReflectionEquation

/-! ### Section 2: Guitar Map, $k$-Derived Solution, and Drinfeld-Twist Theorem -/

section GuitarMapAndKDerived

variable {X : Type*}

/-- The $k$-guitar map $J^k : X \times X \to X \times X$ associated with
$r : X \times X \to X \times X$ and $k : X \to X$, defined by
$J^k(a, b) = (\rho_{k(b)}(a), b)$. -/
def guitarMap (r : X × X → X × X) (k : X → X) (p : X × X) : X × X :=
  (ybeRight r (k p.2) p.1, p.2)

/-- Definitional equality for `YangBaxter.guitarMap`. -/
lemma guitarMap_def (r : X × X → X × X) (k : X → X) (p : X × X) :
    guitarMap r k p = (ybeRight r (k p.2) p.1, p.2) :=
  rfl

/-- Evaluation of `YangBaxter.guitarMap` on a pair $(a, b) \in X \times X$. -/
@[simp, grind =]
lemma guitarMap_apply (r : X × X → X × X) (k : X → X) (a b : X) :
    guitarMap r k (a, b) = (ybeRight r (k b) a, b) :=
  rfl

/-- Bundled equivalence `X × X ≃ X × X` induced by the $k$-guitar map when $r$ is right
non-degenerate. -/
noncomputable def guitarMapEquiv (r : X × X → X × X) (k : X → X) (hr : IsRightNondegenerate r) :
    X × X ≃ X × X where
  toFun := guitarMap r k
  invFun p := ((Equiv.ofBijective _ (hr (k p.2))).symm p.1, p.2)
  left_inv p := by
    rcases p with ⟨a, b⟩
    exact Prod.ext ((Equiv.ofBijective _ (hr (k b))).symm_apply_apply a) rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    exact Prod.ext ((Equiv.ofBijective _ (hr (k b))).apply_symm_apply a) rfl

/-- Evaluation of `YangBaxter.guitarMapEquiv` on a pair $(a, b)$. -/
@[simp, grind =]
lemma guitarMapEquiv_apply (r : X × X → X × X) (k : X → X) (hr : IsRightNondegenerate r)
    (a b : X) :
    guitarMapEquiv r k hr (a, b) = (ybeRight r (k b) a, b) :=
  rfl

/-- Evaluation of the inverse of `YangBaxter.guitarMapEquiv` on a pair $(a, b)$. -/
@[simp, grind =]
lemma guitarMapEquiv_symm_apply (r : X × X → X × X) (k : X → X) (hr : IsRightNondegenerate r)
    (a b : X) :
    (guitarMapEquiv r k hr).symm (a, b) = ((Equiv.ofBijective _ (hr (k b))).symm a, b) :=
  rfl

/-- When $r$ is right non-degenerate, the $k$-guitar map $J^k$ is bijective. -/
theorem bijective_guitarMap (r : X × X → X × X) (k : X → X) (hr : IsRightNondegenerate r) :
    Function.Bijective (guitarMap r k) :=
  (guitarMapEquiv r k hr).bijective

/-- The $k$-derived (or $k$-twisted) map $r^{(k)} = J^k \circ r \circ (J^k)^{-1}$ associated with
a right non-degenerate map $r : X \times X \to X \times X$ and $k : X \to X$. -/
noncomputable def kDerived (r : X × X → X × X) (k : X → X) (hr : IsRightNondegenerate r) :
    X × X → X × X :=
  (guitarMapEquiv r k hr) ∘ r ∘ (guitarMapEquiv r k hr).symm

/-- Definitional equality for `YangBaxter.kDerived`. -/
lemma kDerived_def (r : X × X → X × X) (k : X → X) (hr : IsRightNondegenerate r) :
    kDerived r k hr = (guitarMapEquiv r k hr) ∘ r ∘ (guitarMapEquiv r k hr).symm :=
  rfl

/-- Explicit component formula for the $k$-derived map $r^{(k)}(a, b)$. -/
theorem kDerived_apply (r : X × X → X × X) (k : X → X) (hr : IsRightNondegenerate r) (a b : X) :
    kDerived r k hr (a, b) =
      (ybeRight r (k (ybeRight r b ((Equiv.ofBijective _ (hr (k b))).symm a)))
          (ybeLeft r ((Equiv.ofBijective _ (hr (k b))).symm a) b),
        ybeRight r b ((Equiv.ofBijective _ (hr (k b))).symm a)) := by
  simp only [kDerived_def, Function.comp_apply, guitarMapEquiv_symm_apply]
  rw [ybe_pair_eq r ((Equiv.ofBijective _ (hr (k b))).symm a) b]
  rfl

/-- Evaluation of the right component map of `YangBaxter.kDerived`. -/
theorem ybeRight_kDerived (r : X × X → X × X) (k : X → X) (hr : IsRightNondegenerate r)
    (b a : X) :
    ybeRight (kDerived r k hr) b a =
      ybeRight r b ((Equiv.ofBijective _ (hr (k b))).symm a) := by
  rw [ybeRight_apply, kDerived_apply]

/-- Evaluation of the left component map of `YangBaxter.kDerived`. -/
theorem ybeLeft_kDerived (r : X × X → X × X) (k : X → X) (hr : IsRightNondegenerate r)
    (a b : X) :
    ybeLeft (kDerived r k hr) a b =
      ybeRight r (k (ybeRight r b ((Equiv.ofBijective _ (hr (k b))).symm a)))
        (ybeLeft r ((Equiv.ofBijective _ (hr (k b))).symm a) b) := by
  rw [ybeLeft_apply, kDerived_apply]

/-- The right-derived solution $r' = r^{(\mathrm{id})}$ of a right non-degenerate map
$r : X \times X \to X \times X$. -/
noncomputable def rightDerivedSol (r : X × X → X × X) (hr : IsRightNondegenerate r) :
    X × X → X × X :=
  kDerived r id hr

/-- Definitional equality for `YangBaxter.rightDerivedSol`. -/
lemma rightDerivedSol_def (r : X × X → X × X) (hr : IsRightNondegenerate r) :
    rightDerivedSol r hr = kDerived r id hr :=
  rfl

/-- Explicit component formula for the right-derived map
$r'(a, b) = (\rho_a(\lambda_{\rho_b^{-1}(a)}(b)), a)$. -/
theorem rightDerivedSol_apply (r : X × X → X × X) (hr : IsRightNondegenerate r) (a b : X) :
    rightDerivedSol r hr (a, b) =
      (ybeRight r a (ybeLeft r ((Equiv.ofBijective _ (hr b)).symm a) b), a) := by
  rw [rightDerivedSol_def, kDerived_apply]
  have hba : ybeRight r b ((Equiv.ofBijective _ (hr b)).symm a) = a :=
    (Equiv.ofBijective _ (hr b)).apply_symm_apply a
  simp only [id_eq, hba]

/-- First auxiliary Drinfeld-twist map $\Phi : X^3 \to X^3$ for the $k$-guitar map $J^k$, given by
$\Phi(a, b, c) = (\rho_{k(\rho_{k(c)}(b))}(\rho_{\lambda_b(k(c))}(a)), b, c)$. -/
def guitarPhi (r : X × X → X × X) (k : X → X) (t : X × X × X) : X × X × X :=
  (ybeRight r (k (ybeRight r (k t.2.2) t.2.1)) (ybeRight r (ybeLeft r t.2.1 (k t.2.2)) t.1),
    t.2.1, t.2.2)

/-- Definitional equality for `YangBaxter.guitarPhi`. -/
lemma guitarPhi_def (r : X × X → X × X) (k : X → X) (t : X × X × X) :
    guitarPhi r k t =
      (ybeRight r (k (ybeRight r (k t.2.2) t.2.1)) (ybeRight r (ybeLeft r t.2.1 (k t.2.2)) t.1),
        t.2.1, t.2.2) :=
  rfl

/-- Evaluation of `YangBaxter.guitarPhi` on a triple $(a, b, c)$. -/
@[simp, grind =]
lemma guitarPhi_apply (r : X × X → X × X) (k : X → X) (a b c : X) :
    guitarPhi r k (a, b, c) =
      (ybeRight r (k (ybeRight r (k c) b)) (ybeRight r (ybeLeft r b (k c)) a), b, c) :=
  rfl

/-- Second auxiliary Drinfeld-twist map $\Psi : X^3 \to X^3$ for the $k$-guitar map $J^k$, given by
$\Psi(a, b, c) = (\rho_{\lambda_b(k(c))}(a), \rho_{k(c)}(b), c)$. -/
def guitarPsi (r : X × X → X × X) (k : X → X) (t : X × X × X) : X × X × X :=
  (ybeRight r (ybeLeft r t.2.1 (k t.2.2)) t.1, ybeRight r (k t.2.2) t.2.1, t.2.2)

/-- Definitional equality for `YangBaxter.guitarPsi`. -/
lemma guitarPsi_def (r : X × X → X × X) (k : X → X) (t : X × X × X) :
    guitarPsi r k t =
      (ybeRight r (ybeLeft r t.2.1 (k t.2.2)) t.1, ybeRight r (k t.2.2) t.2.1, t.2.2) :=
  rfl

/-- Evaluation of `YangBaxter.guitarPsi` on a triple $(a, b, c)$. -/
@[simp, grind =]
lemma guitarPsi_apply (r : X × X → X × X) (k : X → X) (a b c : X) :
    guitarPsi r k (a, b, c) = (ybeRight r (ybeLeft r b (k c)) a, ybeRight r (k c) b, c) :=
  rfl

/-- When $r$ is right non-degenerate, `YangBaxter.guitarPhi r k` is bijective. -/
theorem bijective_guitarPhi (r : X × X → X × X) (k : X → X) (hr : IsRightNondegenerate r) :
    Function.Bijective (guitarPhi r k) := by
  let inv : X × X × X → X × X × X := fun t ↦
    ((Equiv.ofBijective _ (hr (ybeLeft r t.2.1 (k t.2.2)))).symm
      ((Equiv.ofBijective _ (hr (k (ybeRight r (k t.2.2) t.2.1)))).symm t.1),
      t.2.1, t.2.2)
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · rintro ⟨a, b, c⟩
    simp only [inv, guitarPhi_apply, Prod.mk.injEq, and_true]
    change (Equiv.ofBijective _ (hr (ybeLeft r b (k c)))).symm
      ((Equiv.ofBijective _ (hr (k (ybeRight r (k c) b)))).symm
        ((Equiv.ofBijective _ (hr (k (ybeRight r (k c) b))))
          ((Equiv.ofBijective _ (hr (ybeLeft r b (k c)))) a))) = a
    simp only [Equiv.symm_apply_apply]
  · rintro ⟨a, b, c⟩
    simp only [inv, guitarPhi_apply, Prod.mk.injEq, and_true]
    change (Equiv.ofBijective _ (hr (k (ybeRight r (k c) b))))
      ((Equiv.ofBijective _ (hr (ybeLeft r b (k c))))
        ((Equiv.ofBijective _ (hr (ybeLeft r b (k c)))).symm
          ((Equiv.ofBijective _ (hr (k (ybeRight r (k c) b)))).symm a))) = a
    simp only [Equiv.apply_symm_apply]

/-- When $r$ is right non-degenerate, `YangBaxter.guitarPsi r k` is bijective. -/
theorem bijective_guitarPsi (r : X × X → X × X) (k : X → X) (hr : IsRightNondegenerate r) :
    Function.Bijective (guitarPsi r k) := by
  let inv : X × X × X → X × X × X := fun t ↦
    let b' := (Equiv.ofBijective _ (hr (k t.2.2))).symm t.2.1
    ((Equiv.ofBijective _ (hr (ybeLeft r b' (k t.2.2)))).symm t.1, b', t.2.2)
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · rintro ⟨a, b, c⟩
    have hb : (Equiv.ofBijective _ (hr (k c))).symm (ybeRight r (k c) b) = b :=
      (Equiv.ofBijective _ (hr (k c))).symm_apply_apply b
    simp only [inv, guitarPsi_apply, hb, Prod.mk.injEq, and_true]
    exact (Equiv.ofBijective _ (hr (ybeLeft r b (k c)))).symm_apply_apply a
  · rintro ⟨a, b, c⟩
    simp only [inv, guitarPsi_apply, Prod.mk.injEq, and_true]
    exact ⟨(Equiv.ofBijective _
        (hr (ybeLeft r ((Equiv.ofBijective _ (hr (k c))).symm b) (k c)))).apply_symm_apply a,
      (Equiv.ofBijective _ (hr (k c))).apply_symm_apply b⟩

/-- First Drinfeld-twist identity (`dt1`) for the $k$-guitar map:
$J^k_{12} \circ \Psi = J^k_{23} \circ \Phi$. -/
theorem guitarMap_dt1 (r : X × X → X × X) (k : X → X) :
    map12 (guitarMap r k) ∘ guitarPsi r k = map23 (guitarMap r k) ∘ guitarPhi r k :=
  funext fun ⟨_, _, _⟩ ↦ rfl

/-- Second Drinfeld-twist identity (`dt2`) for the $k$-guitar map: if $r$ is a Yang--Baxter
solution, then $\Psi \circ r_{12} = r_{12} \circ \Psi$. -/
theorem guitarMap_dt2 {r : X × X → X × X} (hybe : IsYBESolution r) (k : X → X) :
    guitarPsi r k ∘ map12 r = map12 r ∘ guitarPsi r k := by
  have hcomp := (isYBESolution_iff_components r).mp hybe
  funext ⟨a, b, c⟩
  obtain ⟨_, hy2, hy3⟩ := hcomp a b (k c)
  simp only [Function.comp_apply, map12_apply, guitarPsi_apply, Prod.mk.injEq, and_true]
  exact ⟨hy2, hy3⟩

/-- Third Drinfeld-twist identity (`dt3`) for the $k$-guitar map: if $r$ is a Yang--Baxter
solution and $k$ is an $r$-reflection, then $\Phi \circ r_{23} = r_{23} \circ \Phi$. -/
theorem guitarMap_dt3 {r : X × X → X × X} {k : X → X} (hybe : IsYBESolution r)
    (hk : IsReflection r k) :
    guitarPhi r k ∘ map23 r = map23 r ∘ guitarPhi r k := by
  have hy3 : ∀ x y z : X,
      ybeRight r z (ybeRight r y x) =
        ybeRight r (ybeRight r z y) (ybeRight r (ybeLeft r y z) x) :=
    fun x y z ↦ ((isYBESolution_iff_components r).mp hybe x y z).2.2
  have hre := (isReflection_iff_components r k).mp hk
  funext ⟨a, b, c⟩
  obtain ⟨hre1, hre2⟩ := hre b c
  simp only [Function.comp_apply, map23_apply, guitarPhi_apply, Prod.mk.injEq, and_true]
  calc
    ybeRight r (k (ybeRight r (k (ybeRight r c b)) (ybeLeft r b c)))
        (ybeRight r (ybeLeft r (ybeLeft r b c) (k (ybeRight r c b))) a)
      = ybeRight r (ybeRight r (k (ybeRight r (k c) b)) (ybeLeft r b (k c)))
          (ybeRight r (ybeLeft r (ybeLeft r b (k c)) (k (ybeRight r (k c) b))) a) := by
          rw [hre1, hre2]
    _ = ybeRight r (k (ybeRight r (k c) b)) (ybeRight r (ybeLeft r b (k c)) a) :=
          (hy3 a (ybeLeft r b (k c)) (k (ybeRight r (k c) b))).symm

/-- General Drinfeld-twist preservation of `YangBaxter.IsYBESolution`: if bijections
$F : X \times X \simeq X \times X$ and $\Phi, \Psi : X^3 \to X^3$ satisfy `dt1`, `dt2`, `dt3`,
with $\Phi$ or $\Psi$ surjective, then $F \circ r \circ F^{-1}$ is a Yang--Baxter solution. -/
private theorem isYBESolution_drinfeldTwist {r : X × X → X × X} (hybe : IsYBESolution r)
    (F : X × X ≃ X × X) (Phi Psi : X × X × X → X × X × X)
    (hPsi : Function.Surjective Psi)
    (hdt1 : map12 F ∘ Psi = map23 F ∘ Phi)
    (hdt2 : Psi ∘ map12 r = map12 r ∘ Psi)
    (hdt3 : Phi ∘ map23 r = map23 r ∘ Phi) :
    IsYBESolution (F ∘ r ∘ F.symm) := by
  let rF : X × X → X × X := F ∘ r ∘ F.symm
  let A : X × X × X → X × X × X := map12 F ∘ Psi
  have hF12 : map12 rF ∘ map12 F = map12 F ∘ map12 r := funext fun ⟨a, b, c⟩ ↦ by
    simp only [rF, Function.comp_apply, map12_apply, Prod.mk.eta, Equiv.symm_apply_apply]
  have hF23 : map23 rF ∘ map23 F = map23 F ∘ map23 r := funext fun ⟨a, b, c⟩ ↦ by
    simp only [rF, Function.comp_apply, map23_apply]
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  have hA12 : ∀ v : X × X × X, map12 rF (A v) = A (map12 r v) := by
    have hcomp : map12 rF ∘ A = A ∘ map12 r := by
      change map12 rF ∘ (map12 F ∘ Psi) = (map12 F ∘ Psi) ∘ map12 r
      rw [← Function.comp_assoc, hF12, Function.comp_assoc, ← hdt2, Function.comp_assoc]
    exact congr_fun hcomp
  have hA23 : ∀ v : X × X × X, map23 rF (A v) = A (map23 r v) := by
    have hcomp : map23 rF ∘ A = A ∘ map23 r := by
      change map23 rF ∘ (map12 F ∘ Psi) = (map12 F ∘ Psi) ∘ map23 r
      rw [hdt1, ← Function.comp_assoc, hF23, Function.comp_assoc, ← hdt3, Function.comp_assoc]
    exact congr_fun hcomp
  have hmap12_surj : Function.Surjective (map12 F) := by
    rintro ⟨a, b, c⟩
    refine ⟨((F.symm (a, b)).1, (F.symm (a, b)).2, c), ?_⟩
    simp only [map12_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  have hAsurj : Function.Surjective A := hmap12_surj.comp hPsi
  rw [isYBESolution_iff]
  refine funext fun t ↦ ?_
  obtain ⟨u, rfl⟩ := hAsurj t
  have hL : (map12 rF ∘ map23 rF ∘ map12 rF) (A u) =
      A ((map12 r ∘ map23 r ∘ map12 r) u) := by
    simp only [Function.comp_apply, hA12, hA23]
  have hR : (map23 rF ∘ map12 rF ∘ map23 rF) (A u) =
      A ((map23 r ∘ map12 r ∘ map23 r) u) := by
    simp only [Function.comp_apply, hA12, hA23]
  rw [hL, hR, (isYBESolution_iff r).mp hybe]

/-- If $r$ is a right non-degenerate Yang--Baxter solution and $k$ is an $r$-reflection, then the
$k$-derived map $r^{(k)}$ is a Yang--Baxter solution. -/
theorem isYBESolution_kDerived {r : X × X → X × X} {k : X → X} (hybe : IsYBESolution r)
    (hr : IsRightNondegenerate r) (hk : IsReflection r k) :
    IsYBESolution (kDerived r k hr) :=
  isYBESolution_drinfeldTwist hybe (guitarMapEquiv r k hr) (guitarPhi r k) (guitarPsi r k)
    (bijective_guitarPsi r k hr).2 (guitarMap_dt1 r k) (guitarMap_dt2 hybe k)
    (guitarMap_dt3 hybe hk)

/-- The $k$-derived map $r^{(k)}$ of any right non-degenerate map $r$ is right non-degenerate. -/
theorem isRightNondegenerate_kDerived {r : X × X → X × X} (hr : IsRightNondegenerate r)
    (k : X → X) :
    IsRightNondegenerate (kDerived r k hr) := by
  intro b
  have hfun : ybeRight (kDerived r k hr) b =
      ybeRight r b ∘ (Equiv.ofBijective _ (hr (k b))).symm :=
    funext fun a ↦ ybeRight_kDerived r k hr b a
  rw [hfun]
  exact (hr b).comp (Equiv.ofBijective _ (hr (k b))).symm.bijective

/-- Left component injectivity of $r^{(k)}$ when $r$ is a bijective non-degenerate Yang--Baxter
solution and $k$ is an $r$-reflection. -/
theorem injective_ybeLeft_kDerived {r : X × X → X × X} {k : X → X}
    (hr : IsNondegenerateYBESolution r) (hbij : Function.Bijective r) (hk : IsReflection r k)
    (a : X) :
    Function.Injective (ybeLeft (kDerived r k hr.2.2) a) := by
  intro b₁ b₂ h
  let x₁ : X := (Equiv.ofBijective _ (hr.2.2 (k b₁))).symm a
  let x₂ : X := (Equiv.ofBijective _ (hr.2.2 (k b₂))).symm a
  have ha₁ : ybeRight r (k b₁) x₁ = a :=
    (Equiv.ofBijective _ (hr.2.2 (k b₁))).apply_symm_apply a
  have ha₂ : ybeRight r (k b₂) x₂ = a :=
    (Equiv.ofBijective _ (hr.2.2 (k b₂))).apply_symm_apply a
  have hw : ybeRight r (k (ybeRight r b₁ x₁)) (ybeLeft r x₁ b₁) =
      ybeRight r (k (ybeRight r b₂ x₂)) (ybeLeft r x₂ b₂) :=
    (ybeLeft_kDerived r k hr.2.2 a b₁).symm.trans (h.trans (ybeLeft_kDerived r k hr.2.2 a b₂))
  have hre := (isReflection_iff_components r k).mp hk
  have hka : ybeRight r (k a) (ybeLeft r x₁ (k b₁)) =
      ybeRight r (k a) (ybeLeft r x₂ (k b₂)) := by
    calc ybeRight r (k a) (ybeLeft r x₁ (k b₁))
        = ybeRight r (k (ybeRight r (k b₁) x₁)) (ybeLeft r x₁ (k b₁)) := by rw [ha₁]
      _ = k (ybeRight r (k (ybeRight r b₁ x₁)) (ybeLeft r x₁ b₁)) := ((hre x₁ b₁).2).symm
      _ = k (ybeRight r (k (ybeRight r b₂ x₂)) (ybeLeft r x₂ b₂)) := congrArg k hw
      _ = ybeRight r (k (ybeRight r (k b₂) x₂)) (ybeLeft r x₂ (k b₂)) := (hre x₂ b₂).2
      _ = ybeRight r (k a) (ybeLeft r x₂ (k b₂)) := by rw [ha₂]
  have hy : ybeLeft r x₁ (k b₁) = ybeLeft r x₂ (k b₂) := (hr.2.2 (k a)).1 hka
  have hrx : r (x₁, k b₁) = r (x₂, k b₂) := by
    rw [ybe_pair_eq r x₁ (k b₁), ybe_pair_eq r x₂ (k b₂), hy, ha₁, ha₂]
  have hx : x₁ = x₂ := (Prod.mk.inj (hbij.1 hrx)).1
  have hl : ybeLeft r (ybeLeft r x₁ b₁) (k (ybeRight r b₁ x₁)) =
      ybeLeft r (ybeLeft r x₂ b₂) (k (ybeRight r b₂ x₂)) := by
    calc ybeLeft r (ybeLeft r x₁ b₁) (k (ybeRight r b₁ x₁))
        = ybeLeft r (ybeLeft r x₁ (k b₁)) (k (ybeRight r (k b₁) x₁)) := (hre x₁ b₁).1
      _ = ybeLeft r (ybeLeft r x₂ (k b₂)) (k (ybeRight r (k b₂) x₂)) := by rw [hy, ha₁, ha₂]
      _ = ybeLeft r (ybeLeft r x₂ b₂) (k (ybeRight r b₂ x₂)) := ((hre x₂ b₂).1).symm
  have hrw : r (ybeLeft r x₁ b₁, k (ybeRight r b₁ x₁)) =
      r (ybeLeft r x₂ b₂, k (ybeRight r b₂ x₂)) := by
    rw [ybe_pair_eq r (ybeLeft r x₁ b₁) (k (ybeRight r b₁ x₁)),
      ybe_pair_eq r (ybeLeft r x₂ b₂) (k (ybeRight r b₂ x₂)), hl, hw]
  have hlb : ybeLeft r x₁ b₁ = ybeLeft r x₂ b₂ := (Prod.mk.inj (hbij.1 hrw)).1
  exact (hr.2.1 x₂).1 (hx ▸ hlb)

/-- Left component bijectivity of $r^{(k)}$ on a finite set when $r$ is a bijective
non-degenerate Yang--Baxter solution and $k$ is an $r$-reflection. -/
theorem bijective_ybeLeft_kDerived_of_finite [Finite X] {r : X × X → X × X} {k : X → X}
    (hr : IsNondegenerateYBESolution r) (hbij : Function.Bijective r) (hk : IsReflection r k)
    (a : X) :
    Function.Bijective (ybeLeft (kDerived r k hr.2.2) a) :=
  Finite.injective_iff_bijective.mp (injective_ybeLeft_kDerived hr hbij hk a)

/-- On a finite set $X$, if $r$ is a bijective non-degenerate Yang--Baxter solution and $k$ is an
$r$-reflection, then $r^{(k)}$ is a non-degenerate Yang--Baxter solution. -/
theorem isNondegenerateYBESolution_kDerived_of_finite [Finite X] {r : X × X → X × X} {k : X → X}
    (hr : IsNondegenerateYBESolution r) (hbij : Function.Bijective r) (hk : IsReflection r k) :
    IsNondegenerateYBESolution (kDerived r k hr.2.2) :=
  ⟨isYBESolution_kDerived hr.1 hr.2.2 hk,
    ⟨fun a ↦ bijective_ybeLeft_kDerived_of_finite hr hbij hk a,
      isRightNondegenerate_kDerived hr.2.2 k⟩⟩

end GuitarMapAndKDerived

/-! ### Section 3: Iterated Reflection Twists -/

section IteratedReflectionTwists

variable {X : Type*}

/-- For a right non-degenerate map $r : X \times X \to X \times X$ and maps $k, h : X \to X$,
`YangBaxter.iteratedRightComp r hr k h b` is the composite equivalence
$\rho_{h(b)} \circ \rho_{k(h(b))}^{-1} \circ \rho_{k(b)}$ on $X$. -/
noncomputable def iteratedRightComp (r : X × X → X × X) (hr : IsRightNondegenerate r)
    (k h : X → X) (b : X) : X ≃ X :=
  (Equiv.ofBijective (ybeRight r (k b)) (hr (k b))).trans
    ((Equiv.ofBijective (ybeRight r (k (h b))) (hr (k (h b)))).symm.trans
      (Equiv.ofBijective (ybeRight r (h b)) (hr (h b))))

/-- Definitional equality for `YangBaxter.iteratedRightComp`. -/
lemma iteratedRightComp_def (r : X × X → X × X) (hr : IsRightNondegenerate r)
    (k h : X → X) (b : X) :
    iteratedRightComp r hr k h b =
      (Equiv.ofBijective _ (hr (k b))).trans
        ((Equiv.ofBijective _ (hr (k (h b)))).symm.trans (Equiv.ofBijective _ (hr (h b)))) :=
  rfl

/-- Evaluation of `YangBaxter.iteratedRightComp` on an element $a \in X$. -/
@[simp, grind =]
lemma iteratedRightComp_apply (r : X × X → X × X) (hr : IsRightNondegenerate r)
    (k h : X → X) (b a : X) :
    iteratedRightComp r hr k h b a =
      ybeRight r (h b) ((Equiv.ofBijective _ (hr (k (h b)))).symm (ybeRight r (k b) a)) :=
  rfl

/-- Evaluation of the inverse of `YangBaxter.iteratedRightComp` on an element $a \in X$. -/
@[simp, grind =]
lemma iteratedRightComp_symm_apply (r : X × X → X × X) (hr : IsRightNondegenerate r)
    (k h : X → X) (b a : X) :
    (iteratedRightComp r hr k h b).symm a =
      (Equiv.ofBijective _ (hr (k b))).symm
        (ybeRight r (k (h b)) ((Equiv.ofBijective _ (hr (h b))).symm a)) :=
  rfl

/-- Explicit component formula for an iterated reflection twist $(r^{(k)})^{(h)}(a, b)$ in terms of
$\tilde{\rho}_b = \rho_{h(b)} \circ \rho_{k(h(b))}^{-1} \circ \rho_{k(b)}$
(`YangBaxter.iteratedRightComp`). -/
theorem kDerived_kDerived_apply (r : X × X → X × X) (hr : IsRightNondegenerate r)
    (k h : X → X) (a b : X) :
    kDerived (kDerived r k hr) h (isRightNondegenerate_kDerived hr k) (a, b) =
      (iteratedRightComp r hr k h
          (ybeRight r b ((iteratedRightComp r hr k h b).symm a))
          (ybeLeft r ((iteratedRightComp r hr k h b).symm a) b),
        ybeRight r b ((iteratedRightComp r hr k h b).symm a)) := by
  let s := kDerived r k hr
  let hs := isRightNondegenerate_kDerived hr k
  have hJ : ∀ x c : X,
      guitarMapEquiv s h hs (guitarMapEquiv r k hr (x, c)) =
        (iteratedRightComp r hr k h c x, c) := by
    intro x c
    simp only [guitarMapEquiv_apply, s, ybeRight_kDerived, iteratedRightComp_apply]
  have hJsymm : (guitarMapEquiv r k hr).symm ((guitarMapEquiv s h hs).symm (a, b)) =
      ((iteratedRightComp r hr k h b).symm a, b) := by
    apply (guitarMapEquiv r k hr).injective
    apply (guitarMapEquiv s h hs).injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hJ, Equiv.apply_symm_apply]
  change guitarMapEquiv s h hs
      (guitarMapEquiv r k hr (r ((guitarMapEquiv r k hr).symm
        ((guitarMapEquiv s h hs).symm (a, b))))) = _
  rw [hJsymm, ybe_pair_eq r ((iteratedRightComp r hr k h b).symm a) b, hJ]

/-- Composition criterion for iterated reflection twists: $(r^{(k)})^{(h)} = r^{(g)}$ if and only if
$\rho_{h(b)} \circ \rho_{k(h(b))}^{-1} \circ \rho_{k(b)} = \rho_{g(b)}$ for all $b \in X$. -/
theorem kDerived_kDerived_eq_kDerived_iff (r : X × X → X × X) (hr : IsRightNondegenerate r)
    (k h g : X → X) :
    kDerived (kDerived r k hr) h (isRightNondegenerate_kDerived hr k) = kDerived r g hr ↔
      ∀ b : X, ⇑(iteratedRightComp r hr k h b) = ybeRight r (g b) := by
  let eg : X → X ≃ X := fun b ↦ Equiv.ofBijective _ (hr (g b))
  constructor
  · intro heq b
    suffices hsymm : (iteratedRightComp r hr k h b).symm = (eg b).symm by
      have he : iteratedRightComp r hr k h b = eg b := Equiv.symm_bijective.injective hsymm
      exact congrArg DFunLike.coe he
    ext a
    have h2 := congrArg Prod.snd (congr_fun heq (a, b))
    rw [kDerived_kDerived_apply, kDerived_apply] at h2
    exact (hr b).1 h2
  · intro hfg
    have he : ∀ b : X, iteratedRightComp r hr k h b = eg b :=
      fun b ↦ DFunLike.coe_injective (hfg b)
    funext ⟨a, b⟩
    rw [kDerived_kDerived_apply, kDerived_apply, he b,
      he (ybeRight r b ((eg b).symm a))]
    rfl

/-- Triviality criterion for an iterated reflection twist: $(r^{(k)})^{(h)} = r$ if and only if
$\rho_{h(b)} \circ \rho_{k(h(b))}^{-1} \circ \rho_{k(b)} = \mathrm{id}_X$ for all $b \in X$. -/
theorem kDerived_kDerived_eq_self_iff (r : X × X → X × X) (hr : IsRightNondegenerate r)
    (k h : X → X) :
    kDerived (kDerived r k hr) h (isRightNondegenerate_kDerived hr k) = r ↔
      ∀ b : X, iteratedRightComp r hr k h b = Equiv.refl X := by
  constructor
  · intro heq b
    suffices hsymm : (iteratedRightComp r hr k h b).symm = (Equiv.refl X).symm by
      exact Equiv.symm_bijective.injective hsymm
    ext a
    have h2 := congrArg Prod.snd (congr_fun heq (a, b))
    rw [kDerived_kDerived_apply, ← ybeRight_apply] at h2
    exact (hr b).1 h2
  · intro he
    funext ⟨a, b⟩
    rw [kDerived_kDerived_apply, he b, he]
    exact (ybe_pair_eq r a b).symm

/-- The right-derived solution is invariant under $k$-derivation: $(r^{(k)})' = r'$. -/
theorem rightDerivedSol_kDerived (r : X × X → X × X) (hr : IsRightNondegenerate r) (k : X → X) :
    rightDerivedSol (kDerived r k hr) (isRightNondegenerate_kDerived hr k) =
      rightDerivedSol r hr := by
  rw [rightDerivedSol_def, rightDerivedSol_def, kDerived_kDerived_eq_kDerived_iff]
  intro b
  ext a
  simp only [iteratedRightComp_apply, id_eq]
  change ybeRight r b
    ((Equiv.ofBijective _ (hr (k b))).symm ((Equiv.ofBijective _ (hr (k b))) a)) = ybeRight r b a
  rw [Equiv.symm_apply_apply]

end IteratedReflectionTwists

/-! ### Section 4: Permutation Solutions -/

section PermutationSolutions

variable {X : Type*}

/-- The permutation map $r_{\lambda, \rho} : X \times X \to X \times X$ associated with two
permutations $\lambda, \rho \in \mathrm{Sym}(X)$, defined by
$r_{\lambda, \rho}(a, b) = (\lambda(b), \rho(a))$. -/
def permSol (lam rho : Equiv.Perm X) (p : X × X) : X × X :=
  (lam p.2, rho p.1)

/-- Definitional equality for `YangBaxter.permSol`. -/
lemma permSol_def (lam rho : Equiv.Perm X) (p : X × X) :
    permSol lam rho p = (lam p.2, rho p.1) :=
  rfl

/-- Evaluation of `YangBaxter.permSol` on a pair $(a, b) \in X \times X$. -/
@[simp, grind =]
lemma permSol_apply (lam rho : Equiv.Perm X) (a b : X) :
    permSol lam rho (a, b) = (lam b, rho a) :=
  rfl

/-- Every permutation map `YangBaxter.permSol lam rho` is bijective on $X \times X$. -/
theorem bijective_permSol (lam rho : Equiv.Perm X) :
    Function.Bijective (permSol lam rho) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun p ↦ (rho.symm p.2, lam.symm p.1), ?_, ?_⟩
  · rintro ⟨a, b⟩
    simp only [permSol_apply, Equiv.symm_apply_apply]
  · rintro ⟨a, b⟩
    simp only [permSol_apply, Equiv.apply_symm_apply]

/-- Every permutation map `YangBaxter.permSol lam rho` is right non-degenerate. -/
theorem isRightNondegenerate_permSol (lam rho : Equiv.Perm X) :
    IsRightNondegenerate (permSol lam rho) :=
  fun _ ↦ rho.bijective

/-- If $\lambda$ and $\rho$ commute in $\mathrm{Sym}(X)$, then `YangBaxter.permSol lam rho` is a
non-degenerate Yang--Baxter solution. -/
theorem isNondegenerateYBESolution_permSol {lam rho : Equiv.Perm X}
    (hcomm : lam * rho = rho * lam) :
    IsNondegenerateYBESolution (permSol lam rho) := by
  refine ⟨?_, ⟨fun _ ↦ lam.bijective, isRightNondegenerate_permSol lam rho⟩⟩
  rw [isYBESolution_iff_forall]
  intro a b c
  have hb : rho (lam b) = lam (rho b) := by
    simpa only [Equiv.Perm.coe_mul, Function.comp_apply] using
      (Equiv.Perm.ext_iff.mp hcomm.symm b)
  simp only [map12_apply, map23_apply, permSol_apply, hb]

/-- The right-derived solution of `YangBaxter.permSol lam rho` is
`YangBaxter.permSol (rho * lam) 1`. -/
theorem rightDerivedSol_permSol (lam rho : Equiv.Perm X) :
    rightDerivedSol (permSol lam rho) (isRightNondegenerate_permSol lam rho) =
      permSol (rho * lam) 1 := by
  funext ⟨a, b⟩
  rw [rightDerivedSol_apply]
  rfl

/-- For $\rho = 1$, a map $k : X \to X$ is a reflection for `YangBaxter.permSol lam 1` if and only
if $k \circ \lambda = \lambda \circ k$. -/
theorem isReflection_permSol_one_iff (lam : Equiv.Perm X) (k : X → X) :
    IsReflection (permSol lam 1) k ↔ k ∘ lam = lam ∘ k := by
  constructor
  · intro hk
    ext b
    exact (Prod.mk.inj ((isReflection_iff_forall (permSol lam 1) k).mp hk b b)).2
  · intro hcomm
    rw [isReflection_iff_forall]
    intro a b
    simp only [mapK2_apply, permSol_apply, Equiv.Perm.coe_one, id_eq]
    exact Prod.ext rfl (congr_fun hcomm b)

end PermutationSolutions

/-! ### Section 5: Nontrivial Separation Witnesses -/

section ReflectionWitnesses

/-- Positive nontrivial witness: there exist a finite nontrivial set $X$, a bijective
non-degenerate Yang--Baxter solution $r : X \times X \to X \times X$, and a non-identity bijection
$k : X \to X$ that satisfies `YangBaxter.IsReflection r k`. -/
theorem exists_nontrivial_isReflection :
    ∃ (X : Type) (_ : Finite X) (_ : Nontrivial X) (r : X × X → X × X) (k : X → X),
      IsNondegenerateYBESolution r ∧ Function.Bijective r ∧ Function.Bijective k ∧
        k ≠ id ∧ IsReflection r k := by
  let lam : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  refine ⟨Fin 2, inferInstance, inferInstance, permSol lam 1, ⇑lam,
    isNondegenerateYBESolution_permSol (by rw [mul_one, one_mul]),
    bijective_permSol lam 1, lam.bijective, ?_,
    (isReflection_permSol_one_iff lam ⇑lam).mpr rfl⟩
  intro h
  have h0 : lam 0 = 0 := congr_fun h 0
  revert h0
  decide

/-- Negative nontrivial witness: there exist a finite nontrivial set $X$, a bijective
non-degenerate Yang--Baxter solution $r : X \times X \to X \times X$, and a non-identity bijection
$k : X \to X$ that fails `YangBaxter.IsReflection r k`. -/
theorem exists_nontrivial_not_isReflection :
    ∃ (X : Type) (_ : Finite X) (_ : Nontrivial X) (r : X × X → X × X) (k : X → X),
      IsNondegenerateYBESolution r ∧ Function.Bijective r ∧ Function.Bijective k ∧
        k ≠ id ∧ ¬ IsReflection r k := by
  let lam : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let tau : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨Fin 3, inferInstance, inferInstance, permSol lam 1, ⇑tau,
    isNondegenerateYBESolution_permSol (by rw [mul_one, one_mul]),
    bijective_permSol lam 1, tau.bijective, ?_, ?_⟩
  · intro h
    have h1 : tau 1 = 1 := congr_fun h 1
    revert h1
    decide
  · intro hk
    have hcomm := (isReflection_permSol_one_iff lam ⇑tau).mp hk
    have h0 : tau (lam 0) = lam (tau 0) := congr_fun hcomm 0
    revert h0
    decide

end ReflectionWitnesses

end YangBaxter
