module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Pin.Basic
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Spin.Irreducible
public import TauCeti.RepresentationTheory.Spin.LineSign
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Even
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Odd
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# Pin Group Representations: Parity Characters, Chiral Doublets, and Volume Twists

This module develops the representation theory of $\mathrm{Pin}(Q)$ for a quadratic module
$(V, Q)$ over a commutative ring $K$ and its polarized Fock spinor representations:

1. **Parity and sign characters**: when $\mathrm{Cl}(V, Q)$ is nontrivial, each $g \in
   \mathrm{Pin}(Q)$ has a unique parity $\varpi_Q(g) \in \mathbb{Z}/2\mathbb{Z}$ with kernel
   $\mathrm{Spin}(Q)$ and sign $\varepsilon_Q(g) = (-1)^{\varpi_Q(g)}$ satisfying $J(g) =
   \varepsilon_Q(g) g$.
2. **Parity-twist comparison**: the grade involution $J$ of $S = \bigwedge^\bullet_K W$
   intertwines $\rho_{\mathrm{Pin}, P^-}$ with $\varepsilon_Q \otimes \rho_{\mathrm{Pin}, P}$,
   giving a self-intertwiner when $L = 0$.
3. **Even-dimensional half-spin exchange and Pin irreducibility**: when $L = 0$, odd Pin
   elements exchange $S^+$ and $S^-$ and intertwine $\rho_{\mathrm{Spin}}^+$ with conjugated
   $\rho_{\mathrm{Spin}}^-$, making $\rho_{\mathrm{Pin}, P}$ irreducible when
   $\rho_{\mathrm{Spin}}^\pm$ are irreducible and inequivalent (and for every even polarization
   over a separably closed field with $2 \neq 0$).
4. **Odd-dimensional Pin doublets**: irreducibility of $\rho_{\mathrm{Spin}, P}$ implies that of
   $\rho_{\mathrm{Pin}, P}$ and $\rho_{\mathrm{Pin}, P^-}$, while the central odd volume element
   of an orthogonal spanning norm-$-1$ list annihilates all intertwiners between them.

## Main declarations

- `CliffordAlgebra.nontrivial_cliffordAlgebra_of_spinPolarizationData`,
  `CliffordAlgebra.pinParityHom`, `CliffordAlgebra.pinSignChar`,
  `CliffordAlgebra.ker_pinParityHom`, `CliffordAlgebra.ker_pinSignChar_of_neg_one_ne_one`,
  `CliffordAlgebra.ker_pinSignChar`, `TauCeti.conjSpinByPin`, `TauCeti.conjSpinByPinMulEquiv`.
- `TauCeti.SpinPolarizationData.negLineCoordinate_eq_self_of_line_eq_bot`,
  `TauCeti.SpinPolarizationData.pinRepEquivCharTwistNegLineCoordinate`,
  `TauCeti.SpinPolarizationData.pinRepEquivCharTwist`,
  `TauCeti.SpinPolarizationData.oddPinHalfSpinEquiv`,
  `TauCeti.SpinPolarizationData.oddPinHalfSpinEquiv_spinPlusSubrep_apply`,
  `TauCeti.SpinPolarizationData.oddPinHalfSpinSubrepEquiv`,
  `TauCeti.SpinPolarizationData.isIrreducible_pinRep_of_halfSpin`,
  `TauCeti.SpinPolarizationData.isIrreducible_pinRep_of_line_eq_bot`.
- `TauCeti.SpinPolarizationData.isIrreducible_pinRep_of_isIrreducible_spinRep`,
  `TauCeti.SpinPolarizationData.isIrreducible_pinRep_negLineCoordinate_of_isIrreducible_spinRep`,
  `TauCeti.SpinPolarizationData.isIrreducible_pinRep_of_odd`,
  `TauCeti.SpinPolarizationData.isIrreducible_pinRep_negLineCoordinate_of_odd`,
  `TauCeti.SpinPolarizationData.intertwiningMap_pinRep_negLineCoordinate_eq_zero_of_list`,
  `TauCeti.SpinPolarizationData.subsingleton_intertwiningMap_pinRep_negLineCoordinate_of_odd`,
  `TauCeti.SpinPolarizationData.isEmpty_equiv_pinRep_negLineCoordinate_of_odd`,
  `TauCeti.SpinPolarizationData.isEmpty_equiv_pinRep_charTwist_of_odd`.
-/

public section

open CliffordAlgebra Module

namespace CliffordAlgebra

private def zmodTwoSignHom (K : Type*) [CommRing K] : Multiplicative (ZMod 2) →* Kˣ where
  toFun x := Units.map (Int.castRingHom K).toMonoidHom ((-1 : ℤˣ) ^ Multiplicative.toAdd x)
  map_one' := by simp
  map_mul' x y := by rw [toAdd_mul, uzpow_add, map_mul]

section Parity

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- When $K$ is nontrivial and $(V, Q)$ admits a spin polarization $P$, $\mathrm{Cl}(V, Q)$ is
nontrivial because the Fock action sends $1$ to the nonzero identity on $\bigwedge^\bullet_K W$. -/
theorem nontrivial_cliffordAlgebra_of_spinPolarizationData [Nontrivial K]
    {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q) :
    Nontrivial (CliffordAlgebra Q) :=
  (TauCeti.spinAction Q P).domain_nontrivial

variable {Q : QuadraticForm K V} [Nontrivial (CliffordAlgebra Q)]

/-- In a nontrivial Clifford algebra over any commutative ring, a homogeneous unit belongs to a
unique summand of $\mathrm{Cl}^0(V, Q) \oplus \mathrm{Cl}^1(V, Q)$. -/
theorem existsUnique_mem_evenOdd_of_isUnit {x : CliffordAlgebra Q} (hx : IsUnit x)
    (hmem : ∃ p : ZMod 2, x ∈ evenOdd Q p) : ∃! p : ZMod 2, x ∈ evenOdd Q p := by
  obtain ⟨p, hp⟩ := hmem
  refine ⟨p, hp, fun q hq ↦ by_contra fun hqp ↦ hx.ne_zero ?_⟩
  have hpair : ∀ c d : ZMod 2, c ≠ d → (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0) := by decide
  have hbot : x ∈ evenOdd Q 0 ⊓ evenOdd Q 1 :=
    (hpair q p hqp).elim (fun ⟨hq0, hp1⟩ ↦ ⟨hq0 ▸ hq, hp1 ▸ hp⟩)
      fun ⟨hq1, hp0⟩ ↦ ⟨hp0 ▸ hp, hq1 ▸ hq⟩
  rwa [(evenOdd_isCompl Q).inf_eq_bot, Submodule.mem_bot] at hbot

/-- Every element of $\mathrm{Pin}(Q)$ in a nontrivial Clifford algebra belongs to a unique
$\mathbb{Z}/2\mathbb{Z}$-graded piece. -/
theorem existsUnique_mem_evenOdd_pinGroup (g : pinGroup Q) :
    ∃! p : ZMod 2, (g : CliffordAlgebra Q) ∈ evenOdd Q p :=
  existsUnique_mem_evenOdd_of_isUnit ((pinGroup.val_toUnits_apply g) ▸ (pinGroup.toUnits g).isUnit)
    (pinGroup.exists_mem_evenOdd g.2)

variable (Q) in
/-- The homogeneous parity homomorphism $\varpi_Q : \mathrm{Pin}(Q) \to
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ sending each $g \in \mathrm{Pin}(Q)$ to its unique
$\mathbb{Z}/2\mathbb{Z}$-grading degree in $\mathrm{Cl}(V, Q)$. -/
noncomputable def pinParityHom : pinGroup Q →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (pinGroup.exists_mem_evenOdd g.2).choose
  map_one' := by
    rw [(existsUnique_mem_evenOdd_pinGroup (1 : pinGroup Q)).unique
      (pinGroup.exists_mem_evenOdd (1 : pinGroup Q).2).choose_spec
      (by simpa using SetLike.one_mem_graded (evenOdd Q)), ofAdd_zero]
  map_mul' g h := by
    have hmul : ((g * h : pinGroup Q) : CliffordAlgebra Q) ∈
        evenOdd Q ((pinGroup.exists_mem_evenOdd g.2).choose +
          (pinGroup.exists_mem_evenOdd h.2).choose) := by
      simpa using SetLike.mul_mem_graded (pinGroup.exists_mem_evenOdd g.2).choose_spec
        (pinGroup.exists_mem_evenOdd h.2).choose_spec
    rw [(existsUnique_mem_evenOdd_pinGroup (g * h)).unique
      (pinGroup.exists_mem_evenOdd (g * h).2).choose_spec hmul, ofAdd_add]

variable (Q) in
/-- Explicit characterization of `CliffordAlgebra.pinParityHom` via the witness of homogeneous
membership. -/
theorem pinParityHom_def (g : pinGroup Q) :
    pinParityHom Q g = Multiplicative.ofAdd (pinGroup.exists_mem_evenOdd g.2).choose := (rfl)

/-- Every Pin element belongs to the graded summand indexed by the additive value of its parity
character. -/
theorem mem_evenOdd_toAdd_pinParityHom (g : pinGroup Q) :
    (g : CliffordAlgebra Q) ∈ evenOdd Q (Multiplicative.toAdd (pinParityHom Q g)) := by
  rw [pinParityHom_def, toAdd_ofAdd]; exact (pinGroup.exists_mem_evenOdd g.2).choose_spec

/-- The Pin parity homomorphism takes value `Multiplicative.ofAdd p` on $g \in \mathrm{Pin}(Q)$ if
and only if $g \in \mathrm{Cl}^p(V, Q)$. -/
@[simp, grind =]
theorem pinParityHom_eq_ofAdd_iff {g : pinGroup Q} {p : ZMod 2} :
    pinParityHom Q g = Multiplicative.ofAdd p ↔ (g : CliffordAlgebra Q) ∈ evenOdd Q p := by
  refine ⟨fun h ↦ ?_, fun hp ↦ ?_⟩
  · have hmem := mem_evenOdd_toAdd_pinParityHom g; rwa [h, toAdd_ofAdd] at hmem
  · rw [pinParityHom_def]
    exact congrArg Multiplicative.ofAdd ((existsUnique_mem_evenOdd_pinGroup g).unique
      (pinGroup.exists_mem_evenOdd g.2).choose_spec hp)

/-- The Pin parity homomorphism evaluates to $1$ on $g \in \mathrm{Pin}(Q)$ if and only if
$g \in \mathrm{Cl}^0(V, Q)$. -/
@[simp, grind =]
theorem pinParityHom_eq_one_iff {g : pinGroup Q} :
    pinParityHom Q g = 1 ↔ (g : CliffordAlgebra Q) ∈ evenOdd Q 0 := by
  rw [← ofAdd_zero, pinParityHom_eq_ofAdd_iff]

/-- Elements in the image of $\mathrm{Spin}(Q) \hookrightarrow \mathrm{Pin}(Q)$ have trivial Pin
parity. -/
@[simp]
theorem pinParityHom_spinToPin (h : spinGroup Q) : pinParityHom Q (spinToPin Q h) = 1 :=
  pinParityHom_eq_one_iff.mpr (by rw [coe_spinToPin_apply, ← even_toSubmodule]; exact h.2.2)

/-- The kernel of the Pin parity homomorphism $\varpi_Q$ is the image of $\mathrm{Spin}(Q)$ inside
$\mathrm{Pin}(Q)$. -/
theorem ker_pinParityHom : (pinParityHom Q).ker = (spinToPin Q).range := by
  ext g
  rw [MonoidHom.mem_ker, pinParityHom_eq_one_iff, MonoidHom.mem_range]
  refine ⟨fun hg ↦ ⟨⟨g, spinGroup.mem_iff.mpr ⟨g.2, ?_⟩⟩, Subtype.ext (coe_spinToPin_apply _)⟩, ?_⟩
  · rwa [← Subalgebra.mem_toSubmodule, even_toSubmodule]
  · rintro ⟨h, rfl⟩; rw [coe_spinToPin_apply, ← even_toSubmodule]; exact spinGroup.mem_even h.2

/-- A vector $v \in V$ of quadratic norm $Q(v) = -1$ defines an odd Pin element of parity $1$. -/
@[simp]
theorem pinParityHom_ι {v : V} (hv : Q v = -1) :
    pinParityHom Q ⟨ι Q v, ι_mem_pinGroup hv⟩ = Multiplicative.ofAdd 1 :=
  pinParityHom_eq_ofAdd_iff.mpr (ι_mem_evenOdd_one Q v)

variable (Q) in
/-- The Pin sign character $\varepsilon_Q : \mathrm{Pin}(Q) \to K^\times$ sending even Pin elements
to $1$ and odd Pin elements to $-1$. -/
noncomputable def pinSignChar : pinGroup Q →* Kˣ := (zmodTwoSignHom K).comp (pinParityHom Q)

variable (Q) in
/-- Defining formula for `CliffordAlgebra.pinSignChar` via `CliffordAlgebra.pinParityHom`. -/
theorem pinSignChar_def (g : pinGroup Q) :
    pinSignChar Q g =
      Units.map (Int.castRingHom K).toMonoidHom
        ((-1 : ℤˣ) ^ Multiplicative.toAdd (pinParityHom Q g)) := (rfl)

/-- On a Pin element belonging to $\mathrm{Cl}^p(V, Q)$, the Pin sign character evaluates to
$(-1)^p \in K^\times$. -/
theorem pinSignChar_eq_of_mem_evenOdd {g : pinGroup Q} {p : ZMod 2}
    (hg : (g : CliffordAlgebra Q) ∈ evenOdd Q p) :
    pinSignChar Q g = Units.map (Int.castRingHom K).toMonoidHom ((-1 : ℤˣ) ^ p) := by
  rw [pinSignChar_def, pinParityHom_eq_ofAdd_iff.mpr hg, toAdd_ofAdd]

/-- Every even Pin element has Pin sign $1 \in K^\times$. -/
@[simp]
theorem pinSignChar_eq_one_of_mem_even {g : pinGroup Q}
    (hg : (g : CliffordAlgebra Q) ∈ evenOdd Q 0) : pinSignChar Q g = 1 := by
  rw [pinSignChar_eq_of_mem_evenOdd hg, uzpow_zero, map_one]

/-- Every odd Pin element has Pin sign $-1 \in K^\times$. -/
@[simp]
theorem pinSignChar_eq_neg_one_of_mem_odd {g : pinGroup Q}
    (hg : (g : CliffordAlgebra Q) ∈ evenOdd Q 1) : pinSignChar Q g = -1 := by
  ext; simp [pinSignChar_eq_of_mem_evenOdd hg]

/-- The Pin sign character sends every Spin element to $1 \in K^\times$. -/
@[simp]
theorem pinSignChar_spinToPin (h : spinGroup Q) : pinSignChar Q (spinToPin Q h) = 1 :=
  pinSignChar_eq_one_of_mem_even (by rw [coe_spinToPin_apply, ← even_toSubmodule]; exact h.2.2)

/-- A vector $v \in V$ of quadratic norm $Q(v) = -1$ has Pin sign $-1 \in K^\times$. -/
@[simp]
theorem pinSignChar_ι {v : V} (hv : Q v = -1) :
    pinSignChar Q ⟨ι Q v, ι_mem_pinGroup hv⟩ = -1 :=
  pinSignChar_eq_neg_one_of_mem_odd (ι_mem_evenOdd_one Q v)

/-- The grade involution $J$ of $\mathrm{Cl}(V, Q)$ acts on every $g \in \mathrm{Pin}(Q)$ by scalar
multiplication by its Pin sign $\varepsilon_Q(g)$. -/
theorem involute_coe_pinGroup (g : pinGroup Q) :
    involute (g : CliffordAlgebra Q) = (pinSignChar Q g : K) • (g : CliffordAlgebra Q) := by
  rw [involute_eq_uzpow_smul_of_mem_evenOdd (mem_evenOdd_toAdd_pinParityHom g), pinSignChar_def]
  rcases (by decide : ∀ p : ZMod 2, p = 0 ∨ p = 1)
    (Multiplicative.toAdd (pinParityHom Q g)) with hp | hp <;> simp [hp]

/-- When $-1 \neq 1$ in $K$, the kernel of $\varepsilon_Q$ is the image of $\mathrm{Spin}(Q)$. -/
theorem ker_pinSignChar_of_neg_one_ne_one (hK : (-1 : K) ≠ 1) :
    (pinSignChar Q).ker = (spinToPin Q).range := by
  rw [← ker_pinParityHom]
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  rcases (by decide : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1)
      (pinParityHom Q g) with h | h
  · simp [pinSignChar_eq_one_of_mem_even (pinParityHom_eq_one_iff.mp h), h]
  · rw [pinSignChar_eq_neg_one_of_mem_odd (pinParityHom_eq_ofAdd_iff.mp h), h]
    exact ⟨fun hc ↦ absurd (congrArg Units.val hc) hK,
      fun hc ↦ absurd (Multiplicative.ofAdd.injective hc) (by decide)⟩

/-- Whenever $2 \neq 0$ in $K$, the kernel of $\varepsilon_Q$ is the image of $\mathrm{Spin}(Q)$. -/
theorem ker_pinSignChar [NeZero (2 : K)] : (pinSignChar Q).ker = (spinToPin Q).range :=
  ker_pinSignChar_of_neg_one_ne_one fun h ↦ NeZero.ne (2 : K) (by linear_combination -h)

end Parity

/-- An ordered Clifford product of vectors of quadratic norm $-1$ belongs to $\mathrm{Pin}(Q)$. -/
theorem prod_map_ι_mem_pinGroup {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {l : List V} (hl : ∀ x ∈ l, Q x = -1) :
    (l.map (ι Q)).prod ∈ pinGroup Q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_mem (ι_mem_pinGroup (hl a List.mem_cons_self))
      (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

end CliffordAlgebra

namespace TauCeti

section ConjSpinByPin

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- Inversion in $\mathrm{Pin}(Q)$ preserves $\mathbb{Z}/2\mathbb{Z}$-grading parity. -/
theorem pinGroup_inv_mem_evenOdd {g : pinGroup Q} {p : ZMod 2}
    (hg : (g : CliffordAlgebra Q) ∈ evenOdd Q p) :
    ((g⁻¹ : pinGroup Q) : CliffordAlgebra Q) ∈ evenOdd Q p := by
  refine TauCeti.GradedAlgebra.mem_of_mul_mem_add_of_isLeftRegular (evenOdd Q) hg
    ((pinGroup.val_toUnits_apply g) ▸ (pinGroup.toUnits g).isUnit).isRegular.left ?_
  rw [CharTwo.add_self_eq_zero, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
  exact SetLike.one_mem_graded (evenOdd Q)

/-- Conjugation $h \mapsto g h g^{-1}$ of $\mathrm{Spin}(Q)$ by $g \in \mathrm{Pin}(Q)$. -/
def conjSpinByPin (g : pinGroup Q) (h : spinGroup Q) : spinGroup Q :=
  ⟨(g * spinToPin Q h * g⁻¹ : pinGroup Q), by
    refine spinGroup.mem_iff.mpr ⟨(g * spinToPin Q h * g⁻¹ : pinGroup Q).2, ?_⟩
    obtain ⟨p, hp⟩ := pinGroup.exists_mem_evenOdd g.2
    have hh : (h : CliffordAlgebra Q) ∈ evenOdd Q 0 := even_toSubmodule Q ▸ spinGroup.mem_even h.2
    rw [← Subalgebra.mem_toSubmodule, even_toSubmodule, Submonoid.coe_mul, Submonoid.coe_mul,
      coe_spinToPin_apply]
    have hmul := SetLike.mul_mem_graded (SetLike.mul_mem_graded hp hh) (pinGroup_inv_mem_evenOdd hp)
    rwa [add_zero, CharTwo.add_self_eq_zero] at hmul⟩

/-- Explicit subtype formula for `TauCeti.conjSpinByPin`. -/
theorem conjSpinByPin_def (g : pinGroup Q) (h : spinGroup Q) :
    (conjSpinByPin g h : CliffordAlgebra Q) =
      ((g * spinToPin Q h * g⁻¹ : pinGroup Q) : CliffordAlgebra Q) := (rfl)

/-- Applying `spinToPin Q` to `conjSpinByPin g h` yields `g * spinToPin Q h * g⁻¹` in
`pinGroup Q`. -/
@[simp]
theorem spinToPin_conjSpinByPin (g : pinGroup Q) (h : spinGroup Q) :
    spinToPin Q (conjSpinByPin g h) = g * spinToPin Q h * g⁻¹ :=
  Subtype.ext (coe_spinToPin_apply _)

/-- Coercion of `conjSpinByPin g h` to `CliffordAlgebra Q` is `g * h * g⁻¹`. -/
@[simp]
theorem coe_conjSpinByPin (g : pinGroup Q) (h : spinGroup Q) :
    (conjSpinByPin g h : CliffordAlgebra Q) =
      (g : CliffordAlgebra Q) * (h : CliffordAlgebra Q) *
        ((g⁻¹ : pinGroup Q) : CliffordAlgebra Q) := by
  rw [conjSpinByPin_def, Submonoid.coe_mul, Submonoid.coe_mul, coe_spinToPin_apply]

/-- Conjugating a Spin element by `1 : pinGroup Q` is the identity. -/
@[simp]
theorem conjSpinByPin_one_left (h : spinGroup Q) : conjSpinByPin (1 : pinGroup Q) h = h :=
  Subtype.ext (by simp)

/-- Conjugating `1 : spinGroup Q` by any Pin element yields `1`. -/
@[simp]
theorem conjSpinByPin_one_right (g : pinGroup Q) : conjSpinByPin g 1 = 1 :=
  Subtype.ext ((coe_spinToPin_apply _).symm.trans
    (congrArg Subtype.val (by simp [spinToPin_conjSpinByPin] :
      spinToPin Q (conjSpinByPin g 1) = 1)))

/-- Conjugation of $\mathrm{Spin}(Q)$ by $g \in \mathrm{Pin}(Q)$ bundled as a multiplicative
automorphism. -/
def conjSpinByPinMulEquiv (g : pinGroup Q) : spinGroup Q ≃* spinGroup Q where
  toFun := conjSpinByPin g
  invFun := conjSpinByPin g⁻¹
  left_inv h := Subtype.ext <| by
    have h1 : spinToPin Q (conjSpinByPin g⁻¹ (conjSpinByPin g h)) = spinToPin Q h := by
      simp [spinToPin_conjSpinByPin, mul_assoc]
    simpa [coe_spinToPin_apply] using congrArg Subtype.val h1
  right_inv h := Subtype.ext <| by
    have h1 : spinToPin Q (conjSpinByPin g (conjSpinByPin g⁻¹ h)) = spinToPin Q h := by
      simp [spinToPin_conjSpinByPin, mul_assoc]
    simpa [coe_spinToPin_apply] using congrArg Subtype.val h1
  map_mul' h₁ h₂ := Subtype.ext <| by
    have h1 : spinToPin Q (conjSpinByPin g (h₁ * h₂)) =
        spinToPin Q (conjSpinByPin g h₁ * conjSpinByPin g h₂) := by
      simp [spinToPin_conjSpinByPin, mul_assoc]
    exact (coe_spinToPin_apply _).symm.trans
      ((congrArg Subtype.val h1).trans (coe_spinToPin_apply _))

/-- Evaluation of `conjSpinByPinMulEquiv g` agrees with `conjSpinByPin g`. -/
@[simp]
theorem conjSpinByPinMulEquiv_apply (g : pinGroup Q) (h : spinGroup Q) :
    conjSpinByPinMulEquiv g h = conjSpinByPin g h := (rfl)

/-- Evaluation of `(conjSpinByPinMulEquiv g).symm` agrees with `conjSpinByPin g⁻¹`. -/
@[simp]
theorem conjSpinByPinMulEquiv_symm_apply (g : pinGroup Q) (h : spinGroup Q) :
    (conjSpinByPinMulEquiv g).symm h = conjSpinByPin g⁻¹ h := (rfl)

end ConjSpinByPin

namespace SpinPolarizationData

section CommRing

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-- When $L = 0$, negating the remainder coordinate leaves the polarization unchanged: $P^- = P$. -/
theorem negLineCoordinate_eq_self_of_line_eq_bot (hline : P.line = ⊥) :
    P.negLineCoordinate = P := by
  ext1 <;> try rfl
  refine heq_of_eq (LinearMap.ext fun z ↦ ?_)
  have hz : z = 0 := Subtype.ext (Submodule.mem_bot K |>.mp (hline ▸ z.2))
  subst hz
  rw [P.lineCoordinate_negLineCoordinate, map_zero, neg_zero]

private theorem spinAction_negLineCoordinate_eq_self_of_line_eq_bot (hline : P.line = ⊥) :
    spinAction Q P.negLineCoordinate = spinAction Q P := by
  refine CliffordAlgebra.hom_ext <| LinearMap.ext fun v ↦ LinearMap.ext fun s ↦ ?_
  obtain ⟨⟨⟨w, y⟩, l⟩, rfl⟩ := P.decompositionEquiv.surjective v
  simp [P.decompositionEquiv_apply, show (l : V) = 0 from Submodule.mem_bot K |>.mp (hline ▸ l.2)]

/-- Over a nontrivial commutative ring, the grade involution $J$ of $\bigwedge^\bullet_K W$ is a
$\mathrm{Pin}(Q)$-equivariant isomorphism $\rho_{\mathrm{Pin}, P^-} \xrightarrow{\sim}
\varepsilon_Q \otimes \rho_{\mathrm{Pin}, P}$. -/
noncomputable def pinRepEquivCharTwistNegLineCoordinate [Nontrivial K] :
    have : Nontrivial (CliffordAlgebra Q) := nontrivial_cliffordAlgebra_of_spinPolarizationData P
    (pinRep Q P.negLineCoordinate).Equiv
      (Representation.charTwist (pinSignChar Q) (pinRep Q P)) :=
  have : Nontrivial (CliffordAlgebra Q) := nontrivial_cliffordAlgebra_of_spinPolarizationData P
  Representation.Equiv.mk (involuteEquiv (Q := (0 : QuadraticForm K P.W))).toLinearEquiv
    fun g ↦ LinearMap.ext fun s ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply,
        involuteEquiv_apply, pinRep_apply, P.spinAction_negLineCoordinate_apply, involute_involute,
        involute_coe_pinGroup, map_smul, LinearMap.smul_apply, Representation.charTwist_apply]

/-- Forward application of `P.pinRepEquivCharTwistNegLineCoordinate` is grade involution. -/
@[simp]
theorem pinRepEquivCharTwistNegLineCoordinate_apply [Nontrivial K] (s : ExteriorAlgebra K P.W) :
    P.pinRepEquivCharTwistNegLineCoordinate s = involute s := (rfl)

/-- Inverse application of `P.pinRepEquivCharTwistNegLineCoordinate` is grade involution. -/
@[simp]
theorem pinRepEquivCharTwistNegLineCoordinate_symm_apply [Nontrivial K]
    (s : ExteriorAlgebra K P.W) :
    P.pinRepEquivCharTwistNegLineCoordinate.symm s = involute s := (rfl)

/-- When $L = 0$ over a nontrivial commutative ring, the grade involution $J$ of
$\bigwedge^\bullet_K W$ is a $\mathrm{Pin}(Q)$-equivariant self-intertwiner
$\rho_{\mathrm{Pin}, P} \xrightarrow{\sim} \varepsilon_Q \otimes \rho_{\mathrm{Pin}, P}$. -/
noncomputable def pinRepEquivCharTwist [Nontrivial K] (hline : P.line = ⊥) :
    have : Nontrivial (CliffordAlgebra Q) := nontrivial_cliffordAlgebra_of_spinPolarizationData P
    (pinRep Q P).Equiv (Representation.charTwist (pinSignChar Q) (pinRep Q P)) :=
  have : Nontrivial (CliffordAlgebra Q) := nontrivial_cliffordAlgebra_of_spinPolarizationData P
  Representation.Equiv.mk (involuteEquiv (Q := (0 : QuadraticForm K P.W))).toLinearEquiv
    fun g ↦ LinearMap.ext fun s ↦ by
      have hact : spinAction Q P (g : CliffordAlgebra Q) s =
          spinAction Q P.negLineCoordinate (g : CliffordAlgebra Q) s := by
        rw [P.spinAction_negLineCoordinate_eq_self_of_line_eq_bot hline]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply,
        involuteEquiv_apply, pinRep_apply, Representation.charTwist_apply, LinearMap.smul_apply]
      rw [hact, P.spinAction_negLineCoordinate_apply, involute_involute, involute_coe_pinGroup,
        map_smul, LinearMap.smul_apply]

/-- Forward application of `P.pinRepEquivCharTwist hline` is grade involution. -/
@[simp]
theorem pinRepEquivCharTwist_apply [Nontrivial K] (hline : P.line = ⊥)
    (s : ExteriorAlgebra K P.W) : P.pinRepEquivCharTwist hline s = involute s := (rfl)

/-- Inverse application of `P.pinRepEquivCharTwist hline` is grade involution. -/
@[simp]
theorem pinRepEquivCharTwist_symm_apply [Nontrivial K] (hline : P.line = ⊥)
    (s : ExteriorAlgebra K P.W) : (P.pinRepEquivCharTwist hline).symm s = involute s := (rfl)

/-- When $L = 0$, every odd Pin element $g \in \mathrm{Pin}(Q) \cap \mathrm{Cl}^1(V, Q)$ maps $S^+$
onto $S^-$. -/
theorem map_pinRep_spinPlus_eq_spinMinus (hline : P.line = ⊥) (g : pinGroup Q)
    (hg : (g : CliffordAlgebra Q) ∈ evenOdd Q 1) :
    (spinPlus Q P).map (pinRep Q P g) = spinMinus Q P := by
  refine le_antisymm (pinRep_apply Q P g ▸ map_spinAction_spinPlus_le_spinMinus P hline hg)
    fun t ht ↦ ⟨pinRep Q P g⁻¹ t,
      map_spinAction_spinMinus_le_spinPlus P hline (pinGroup_inv_mem_evenOdd hg)
        ⟨t, ht, by rw [pinRep_apply]⟩, ?_⟩
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- When $L = 0$, every odd Pin element $g \in \mathrm{Pin}(Q) \cap \mathrm{Cl}^1(V, Q)$ maps $S^-$
onto $S^+$. -/
theorem map_pinRep_spinMinus_eq_spinPlus (hline : P.line = ⊥) (g : pinGroup Q)
    (hg : (g : CliffordAlgebra Q) ∈ evenOdd Q 1) :
    (spinMinus Q P).map (pinRep Q P g) = spinPlus Q P := by
  refine le_antisymm (pinRep_apply Q P g ▸ map_spinAction_spinMinus_le_spinPlus P hline hg)
    fun t ht ↦ ⟨pinRep Q P g⁻¹ t,
      map_spinAction_spinPlus_le_spinMinus P hline (pinGroup_inv_mem_evenOdd hg)
        ⟨t, ht, by rw [pinRep_apply]⟩, ?_⟩
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- Linear isomorphism $S^+ \simeq_K S^-$ induced by an odd Pin element $g \in \mathrm{Pin}(Q) \cap
\mathrm{Cl}^1(V, Q)$ when $L = 0$, with inverse induced by $g^{-1}$. -/
noncomputable def oddPinHalfSpinEquiv (hline : P.line = ⊥) (g : pinGroup Q)
    (hg : (g : CliffordAlgebra Q) ∈ evenOdd Q 1) : spinPlus Q P ≃ₗ[K] spinMinus Q P where
  toFun s := ⟨pinRep Q P g s, (P.map_pinRep_spinPlus_eq_spinMinus hline g hg) ▸ ⟨s, s.2, rfl⟩⟩
  invFun t := ⟨pinRep Q P g⁻¹ t,
    (P.map_pinRep_spinMinus_eq_spinPlus hline g⁻¹ (pinGroup_inv_mem_evenOdd hg)) ▸ ⟨t, t.2, rfl⟩⟩
  left_inv s := Subtype.ext <| by
    change (pinRep Q P g⁻¹ * pinRep Q P g) (s : ExteriorAlgebra K P.W) = s
    rw [← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  right_inv t := Subtype.ext <| by
    change (pinRep Q P g * pinRep Q P g⁻¹) (t : ExteriorAlgebra K P.W) = t
    rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  map_add' s₁ s₂ := Subtype.ext (map_add (pinRep Q P g) (s₁ : ExteriorAlgebra K P.W) s₂)
  map_smul' r s := Subtype.ext (map_smul (pinRep Q P g) r (s : ExteriorAlgebra K P.W))

/-- Coercion of `P.oddPinHalfSpinEquiv hline g hg s` agrees with `pinRep Q P g s`. -/
@[simp]
theorem coe_oddPinHalfSpinEquiv_apply (hline : P.line = ⊥) (g : pinGroup Q)
    (hg : (g : CliffordAlgebra Q) ∈ evenOdd Q 1) (s : spinPlus Q P) :
    (P.oddPinHalfSpinEquiv hline g hg s : ExteriorAlgebra K P.W) = pinRep Q P g s := (rfl)

/-- Coercion of `(P.oddPinHalfSpinEquiv hline g hg).symm t` agrees with `pinRep Q P g⁻¹ t`. -/
@[simp]
theorem coe_oddPinHalfSpinEquiv_symm_apply (hline : P.line = ⊥) (g : pinGroup Q)
    (hg : (g : CliffordAlgebra Q) ∈ evenOdd Q 1) (t : spinMinus Q P) :
    ((P.oddPinHalfSpinEquiv hline g hg).symm t : ExteriorAlgebra K P.W) = pinRep Q P g⁻¹ t := (rfl)

/-- Conjugation intertwining formula for `TauCeti.SpinPolarizationData.oddPinHalfSpinEquiv`:
$\rho_{\mathrm{Pin}}(g)(\rho_{\mathrm{Spin}}^+(h) s) = \rho_{\mathrm{Spin}}^-(g h g^{-1})
(\rho_{\mathrm{Pin}}(g) s)$ for every odd Pin element $g$, $h \in \mathrm{Spin}(Q)$, and
$s \in S^+$. -/
theorem oddPinHalfSpinEquiv_spinPlusSubrep_apply (hline : P.line = ⊥) (g : pinGroup Q)
    (hg : (g : CliffordAlgebra Q) ∈ evenOdd Q 1) (h : spinGroup Q)
    (s : (spinPlusSubrep P hline).toSubmodule) :
    P.oddPinHalfSpinEquiv hline g hg
        (LinearEquiv.ofEq _ _ (toSubmodule_spinPlusSubrep P hline)
          ((spinPlusSubrep P hline).toRepresentation h s)) =
      LinearEquiv.ofEq _ _ (toSubmodule_spinMinusSubrep P hline)
        ((spinMinusSubrep P hline).toRepresentation (conjSpinByPin g h)
          (LinearEquiv.ofEq _ _ (toSubmodule_spinMinusSubrep P hline).symm
            (P.oddPinHalfSpinEquiv hline g hg
              (LinearEquiv.ofEq _ _ (toSubmodule_spinPlusSubrep P hline) s)))) := by
  apply Subtype.ext
  simp only [coe_oddPinHalfSpinEquiv_apply, LinearEquiv.coe_ofEq_apply,
    Subrepresentation.toRepresentation_apply, LinearMap.coe_restrict_apply,
    pinRep_apply, spinRep_apply, coe_conjSpinByPin, map_mul, mul_apply_eq_comp]
  have hcancel : spinAction Q P ((g⁻¹ : pinGroup Q) : CliffordAlgebra Q)
      (spinAction Q P (g : CliffordAlgebra Q) (s : ExteriorAlgebra K P.W)) = s := by
    rw [← mul_apply_eq_comp, ← map_mul, ← Submonoid.coe_mul, inv_mul_cancel,
      OneMemClass.coe_one, map_one, one_apply_eq_self]
  rw [hcancel]

/-- Equivalence of $\mathrm{Spin}(Q)$-representations between $\rho_{\mathrm{Spin}}^+$ and
$\rho_{\mathrm{Spin}}^-$ precomposed with conjugation by an odd Pin element $g$. -/
noncomputable def oddPinHalfSpinSubrepEquiv (hline : P.line = ⊥) (g : pinGroup Q)
    (hg : (g : CliffordAlgebra Q) ∈ evenOdd Q 1) :
    (spinPlusSubrep P hline).toRepresentation.Equiv
      ((spinMinusSubrep P hline).toRepresentation.comp (conjSpinByPinMulEquiv g).toMonoidHom) :=
  Representation.Equiv.mk
    ((LinearEquiv.ofEq _ _ (toSubmodule_spinPlusSubrep P hline)).trans
      ((P.oddPinHalfSpinEquiv hline g hg).trans
        (LinearEquiv.ofEq _ _ (toSubmodule_spinMinusSubrep P hline).symm)))
    fun h ↦ LinearMap.ext fun s ↦ Subtype.ext <| by
      simpa using congrArg Subtype.val
        (P.oddPinHalfSpinEquiv_spinPlusSubrep_apply hline g hg h s)

/-- Coercion of `P.oddPinHalfSpinSubrepEquiv hline g hg s` agrees with `pinRep Q P g s`. -/
@[simp]
theorem coe_oddPinHalfSpinSubrepEquiv_apply (hline : P.line = ⊥) (g : pinGroup Q)
    (hg : (g : CliffordAlgebra Q) ∈ evenOdd Q 1) (s : (spinPlusSubrep P hline).toSubmodule) :
    (P.oddPinHalfSpinSubrepEquiv hline g hg s : ExteriorAlgebra K P.W) = pinRep Q P g s := (rfl)

/-- Coercion of `(P.oddPinHalfSpinSubrepEquiv hline g hg).symm t` agrees with
`pinRep Q P g⁻¹ t`. -/
@[simp]
theorem coe_oddPinHalfSpinSubrepEquiv_symm_apply (hline : P.line = ⊥) (g : pinGroup Q)
    (hg : (g : CliffordAlgebra Q) ∈ evenOdd Q 1) (t : (spinMinusSubrep P hline).toSubmodule) :
    ((P.oddPinHalfSpinSubrepEquiv hline g hg).symm t : ExteriorAlgebra K P.W) =
      pinRep Q P g⁻¹ t := (rfl)

end CommRing

private theorem subrep_le_of_inf_ne_bot {K G W : Type*} [Field K] [Monoid G]
    [AddCommGroup W] [Module K W] {ρ : Representation K G W}
    (U S : Subrepresentation ρ) [S.toRepresentation.IsIrreducible] (hinter : U ⊓ S ≠ ⊥) :
    S.toSubmodule ≤ U.toSubmodule := by
  let Wsub : Subrepresentation S.toRepresentation :=
    { toSubmodule := U.toSubmodule.comap S.toSubmodule.subtype
      apply_mem_toSubmodule h x hx := U.apply_mem_toSubmodule h hx }
  have hWsub_ne : Wsub ≠ ⊥ := fun hc ↦ hinter <| Subrepresentation.toSubmodule_injective <| by
    rw [Subrepresentation.toSubmodule_inf, Subrepresentation.toSubmodule_bot, eq_bot_iff]
    intro x ⟨hxU, hxS⟩
    have hxW : (⟨x, hxS⟩ : S.toSubmodule) ∈ Wsub.toSubmodule := hxU
    rw [hc, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hxW
    simpa using congrArg Subtype.val hxW
  have hWtop : Wsub = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top Wsub).resolve_left hWsub_ne
  exact fun x hx ↦ show (⟨x, hx⟩ : S.toSubmodule) ∈ Wsub.toSubmodule by
    rw [hWtop, Subrepresentation.toSubmodule_top]; trivial

private noncomputable def projEquivOfInfEqBot {K G W : Type*} [Field K] [Monoid G]
    [AddCommGroup W] [Module K W] {ρ : Representation K G W}
    {U S₁ S₂ : Subrepresentation ρ} [S₁.toRepresentation.IsIrreducible]
    (hU : U.toSubmodule ≠ ⊥) (hcompl : IsCompl S₁ S₂) (hInt : U ⊓ S₂ = ⊥) :
    U.toRepresentation.Equiv S₁.toRepresentation := by
  let π := (Representation.IntertwiningMap.fst K S₁.toRepresentation S₂.toRepresentation).comp
    ((Subrepresentation.equivProdOfIsCompl hcompl).toIntertwiningMap.comp U.subtype)
  have hinj : Function.Injective π := by
    change Function.Injective π.toLinearMap
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro ⟨u, hu⟩ h0
    rw [LinearMap.mem_ker] at h0; rw [Submodule.mem_bot]; apply Subtype.ext
    have hfst : (Subrepresentation.equivProdOfIsCompl hcompl u).1 = 0 := by simpa [π] using h0
    have hsum := (Subrepresentation.equivProdOfIsCompl hcompl).symm_apply_apply u
    rw [Subrepresentation.equivProdOfIsCompl_symm_apply, hfst, ZeroMemClass.coe_zero,
      zero_add] at hsum
    have hmem : u ∈ (U ⊓ S₂).toSubmodule :=
      ⟨hu, hsum ▸ (Subrepresentation.equivProdOfIsCompl hcompl u).2.2⟩
    rwa [hInt, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem
  have hne : π ≠ 0 := fun hc ↦ by
    obtain ⟨u0, hu0, hu0_ne⟩ := U.toSubmodule.exists_mem_ne_zero_of_ne_bot hU
    have happ := DFunLike.congr_fun hc ⟨u0, hu0⟩
    simp only [Representation.IntertwiningMap.coe_zero, Pi.zero_apply] at happ
    exact hu0_ne (congrArg Subtype.val (hinj (a₂ := (0 : U.toSubmodule))
      (happ.trans (map_zero π).symm)))
  exact π.ofBijective ⟨hinj,
    (Representation.IsIrreducible.surjective_or_eq_zero π).resolve_right hne⟩

section EvenField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-- When $W \neq 0$ over a field $K$, there exists $v = w - w' \in V$ with $Q(v) = -1$, so
$\iota_Q(v) \in \mathrm{Pin}(Q) \cap \mathrm{Cl}^1(V, Q)$. -/
theorem exists_ι_mem_pinGroup_and_evenOdd_one_of_W_ne_bot (hW : P.W ≠ ⊥) :
    ∃ v : V, Q v = -1 ∧ ι Q v ∈ pinGroup Q ∧ ι Q v ∈ evenOdd Q 1 := by
  obtain ⟨x, hxW, hx0⟩ := P.W.exists_mem_ne_zero_of_ne_bot hW
  let x' : P.W := ⟨x, hxW⟩
  have hpair : ∃ y : P.W', QuadraticMap.polar Q x y ≠ 0 := by
    by_contra! hall; exact hx0 (congrArg Subtype.val (P.pairing_separatingLeft x' hall))
  obtain ⟨y, hy0⟩ := hpair
  let y' : P.W' := (QuadraticMap.polar Q x y)⁻¹ • y
  have hQxy : Q (x - (y' : V)) = -1 := by
    rw [show x - (y' : V) = (x' : V) + ((-y' : P.W') : V) + ((0 : P.line) : V) by
      simp [x', sub_eq_add_neg], P.quadraticForm_coe_add_coe_add_coe, Submodule.coe_zero,
      map_zero, add_zero, Submodule.coe_neg, QuadraticMap.polar_neg_right, Submodule.coe_smul,
      QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hy0]
  exact ⟨x - (y' : V), hQxy, ι_mem_pinGroup hQxy, ι_mem_evenOdd_one Q _⟩

private theorem W_ne_bot_of_isIrreducible_spinMinusSubrep (hline : P.line = ⊥)
    [hM : (spinMinusSubrep P hline).toRepresentation.IsIrreducible] : P.W ≠ ⊥ := fun hW ↦ by
  have hnontriv : Nontrivial (spinMinusSubrep P hline).toSubmodule := hM.nontrivial
  rw [toSubmodule_spinMinusSubrep] at hnontriv
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩, hne⟩ := hnontriv
  have hzero (u : ExteriorAlgebra K P.W) (hu : u ∈ spinMinus Q P) : u = 0 := by
    rw [spinMinus_def] at hu
    induction u, hu using CliffordAlgebra.odd_induction with
    | ι v => simp [show v = 0 from Subtype.ext (Submodule.mem_bot K |>.mp (hW ▸ v.2))]
    | add a b _ _ ha hb => rw [ha, hb, add_zero]
    | ι_mul_ι_mul m₁ m₂ a _ ha => rw [ha, mul_zero]
  exact hne (Subtype.ext ((hzero s hs).trans (hzero t ht).symm))

/-- Over any field $K$, if $L = 0$ and $\rho_{\mathrm{Spin}}^+$ and $\rho_{\mathrm{Spin}}^-$ are
irreducible and inequivalent, then $\rho_{\mathrm{Pin}, P}$ on $S = S^+ \oplus S^-$ is irreducible
(irreducibility of $\rho_{\mathrm{Spin}}^-$ forces $W \neq 0$, supplying an odd Pin element). -/
theorem isIrreducible_pinRep_of_halfSpin (hline : P.line = ⊥)
    [hPlus : (spinPlusSubrep P hline).toRepresentation.IsIrreducible]
    [hMinus : (spinMinusSubrep P hline).toRepresentation.IsIrreducible]
    (hineq : IsEmpty ((spinPlusSubrep P hline).toRepresentation.Equiv
      (spinMinusSubrep P hline).toRepresentation)) :
    (pinRep Q P).IsIrreducible := by
  obtain ⟨v, _, hvPin, hvOdd⟩ := P.exists_ι_mem_pinGroup_and_evenOdd_one_of_W_ne_bot
    (P.W_ne_bot_of_isIrreducible_spinMinusSubrep hline)
  let gOdd : pinGroup Q := ⟨ι Q v, hvPin⟩
  have : Nontrivial (ExteriorAlgebra K P.W) := inferInstance
  refine ⟨fun U ↦ or_iff_not_imp_left.mpr fun hU0 ↦ ?_⟩
  let Uspin : Subrepresentation (spinRep Q P) :=
    { toSubmodule := U.toSubmodule
      apply_mem_toSubmodule h u hu := by
        simpa [pinRep_apply, spinRep_apply, coe_spinToPin_apply] using
          U.apply_mem_toSubmodule (spinToPin Q h) hu }
  have hUspin_ne : Uspin.toSubmodule ≠ ⊥ := fun hc ↦
    hU0 (Subrepresentation.toSubmodule_injective
      (hc.trans (Subrepresentation.toSubmodule_bot (ρ := pinRep Q P)).symm))
  have hcompl := isCompl_spinPlusSubrep_spinMinusSubrep P hline
  have hinter : Uspin ⊓ spinPlusSubrep P hline ≠ ⊥ ∨ Uspin ⊓ spinMinusSubrep P hline ≠ ⊥ := by
    by_contra! hboth
    exact hineq.false ((projEquivOfInfEqBot hUspin_ne hcompl hboth.2).symm.trans
      (projEquivOfInfEqBot hUspin_ne hcompl.symm hboth.1))
  apply Subrepresentation.toSubmodule_injective
  rw [Subrepresentation.toSubmodule_top, eq_top_iff, ← spinPlus_sup_spinMinus P, sup_le_iff]
  rcases hinter with hPlusNe | hMinusNe
  · have hle : spinPlus Q P ≤ U.toSubmodule :=
      toSubmodule_spinPlusSubrep P hline ▸
        subrep_le_of_inf_ne_bot Uspin (spinPlusSubrep P hline) hPlusNe
    refine ⟨hle, ?_⟩
    rw [← P.map_pinRep_spinPlus_eq_spinMinus hline gOdd hvOdd]
    rintro _ ⟨s, hs, rfl⟩; exact U.apply_mem_toSubmodule gOdd (hle hs)
  · have hle : spinMinus Q P ≤ U.toSubmodule :=
      toSubmodule_spinMinusSubrep P hline ▸
        subrep_le_of_inf_ne_bot Uspin (spinMinusSubrep P hline) hMinusNe
    refine ⟨?_, hle⟩
    rw [← P.map_pinRep_spinMinus_eq_spinPlus hline gOdd hvOdd]
    rintro _ ⟨s, hs, rfl⟩; exact U.apply_mem_toSubmodule gOdd (hle hs)

/-- Over a separably closed field of characteristic different from $2$, $\rho_{\mathrm{Pin}, P}$ is
irreducible for every finite-dimensional even polarization ($L = 0$), including when $W = 0$. -/
theorem isIrreducible_pinRep_of_line_eq_bot [IsSepClosed K] [NeZero (2 : K)]
    [FiniteDimensional K V] (hline : P.line = ⊥) :
    (pinRep Q P).IsIrreducible := by
  by_cases hW : P.W = ⊥
  · have hfinS : finrank K (ExteriorAlgebra K P.W) = 1 := by
      rw [TauCeti.ExteriorAlgebra.finrank_eq_two_pow, Submodule.finrank_eq_zero.mpr hW, pow_zero]
    exact Representation.isIrreducible_of_finrank_eq_one _ hfinS
  · have : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
    have : (spinPlusSubrep P hline).toRepresentation.IsIrreducible :=
      isIrreducible_spinPlusSubrep P hline
    have : (spinMinusSubrep P hline).toRepresentation.IsIrreducible :=
      isIrreducible_spinMinusSubrep P hline hW
    exact P.isIrreducible_pinRep_of_halfSpin hline
      (isEmpty_equiv_spinPlusSubrep_spinMinusSubrep P hline)

end EvenField

section OddField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-- Whenever $\rho_{\mathrm{Spin}, P}$ is irreducible, $\rho_{\mathrm{Pin}, P}$ is irreducible. -/
theorem isIrreducible_pinRep_of_isIrreducible_spinRep [(spinRep Q P).IsIrreducible] :
    (pinRep Q P).IsIrreducible := by
  have : Nontrivial (ExteriorAlgebra K P.W) := inferInstance
  refine ⟨fun U ↦ ?_⟩
  let Uspin : Subrepresentation (spinRep Q P) :=
    { toSubmodule := U.toSubmodule
      apply_mem_toSubmodule h u hu := by
        simpa [pinRep_apply, spinRep_apply, coe_spinToPin_apply] using
          U.apply_mem_toSubmodule (spinToPin Q h) hu }
  rcases IsSimpleOrder.eq_bot_or_eq_top Uspin with h | h
  · exact Or.inl <| Subrepresentation.toSubmodule_injective <|
      (congrArg Subrepresentation.toSubmodule h).trans Subrepresentation.toSubmodule_bot.symm
  · exact Or.inr <| Subrepresentation.toSubmodule_injective <|
      (congrArg Subrepresentation.toSubmodule h).trans Subrepresentation.toSubmodule_top.symm

/-- Whenever $\rho_{\mathrm{Spin}, P}$ is irreducible, $\rho_{\mathrm{Pin}, P^-}$ is irreducible. -/
theorem isIrreducible_pinRep_negLineCoordinate_of_isIrreducible_spinRep
    [(spinRep Q P).IsIrreducible] : (pinRep Q P.negLineCoordinate).IsIrreducible := by
  have : (spinRep Q P.negLineCoordinate).IsIrreducible :=
    Representation.isIrreducible_of_linearEquiv P.spinRepEquivNegLineCoordinate.toLinearEquiv
      (fun g s ↦ Representation.IntertwiningMap.isIntertwining _ _
        P.spinRepEquivNegLineCoordinate.toIntertwiningMap g s) inferInstance
  exact P.negLineCoordinate.isIrreducible_pinRep_of_isIrreducible_spinRep

/-- Over a separably closed field with $2 \neq 0$, $\rho_{\mathrm{Pin}, P}$ is irreducible in odd
dimension. -/
theorem isIrreducible_pinRep_of_odd [IsSepClosed K] [NeZero (2 : K)]
    (hodd : Odd (finrank K V)) : (pinRep Q P).IsIrreducible := by
  obtain ⟨l, hl⟩ := hodd
  have : (spinRep Q P).IsIrreducible := spinRep_isIrreducible_of_odd P l hl
  exact P.isIrreducible_pinRep_of_isIrreducible_spinRep

/-- Over a separably closed field with $2 \neq 0$, $\rho_{\mathrm{Pin}, P^-}$ is irreducible in odd
dimension. -/
theorem isIrreducible_pinRep_negLineCoordinate_of_odd [IsSepClosed K] [NeZero (2 : K)]
    (hodd : Odd (finrank K V)) :
    (pinRep Q P.negLineCoordinate).IsIrreducible := by
  obtain ⟨l, hl⟩ := hodd
  have : (spinRep Q P).IsIrreducible := spinRep_isIrreducible_of_odd P l hl
  exact P.isIrreducible_pinRep_negLineCoordinate_of_isIrreducible_spinRep

/-- Over a field with $2 \neq 0$ and finite-dimensional $W$, if $(V, Q)$ admits a spanning pairwise
orthogonal list of odd length with $Q(e_k) = -1$, every $\mathrm{Pin}(Q)$-intertwiner from
$\rho_{\mathrm{Pin}, P}$ to $\rho_{\mathrm{Pin}, P^-}$ vanishes. -/
theorem intertwiningMap_pinRep_negLineCoordinate_eq_zero_of_list
    [NeZero (2 : K)] [FiniteDimensional K P.W]
    {l : List V} (hl : l.Pairwise Q.IsOrtho) (hlen : Odd l.length)
    (hspan : Submodule.span K {x : V | x ∈ l} = ⊤) (hQl : ∀ x ∈ l, Q x = -1)
    (f : Representation.IntertwiningMap (pinRep Q P) (pinRep Q P.negLineCoordinate)) :
    f = 0 := by
  let ω : pinGroup Q := ⟨(l.map (ι Q)).prod, prod_map_ι_mem_pinGroup hQl⟩
  obtain ⟨a, hsq, hP, hN⟩ := P.exists_spinAction_volume_eq_algebraMap hl hlen hspan
  have hQne : ∀ x ∈ l, Q x ≠ 0 := fun x hx ↦ hQl x hx ▸ neg_ne_zero.mpr one_ne_zero
  have ha : a ≠ 0 := fun ha0 ↦
    neg_one_pow_choose_two_mul_prod_map_ne_zero hQne (by rw [← hsq, ha0, mul_zero])
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun s ↦ ?_)
  have hf := Representation.IntertwiningMap.isIntertwining _ _ f ω s
  rw [pinRep_apply, pinRep_apply] at hf
  change f (spinAction Q P (l.map (ι Q)).prod s) =
    spinAction Q P.negLineCoordinate (l.map (ι Q)).prod (f s) at hf
  rw [hP, hN, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul, neg_smul] at hf
  have h2a : (2 * a) • f s = 0 := by
    rw [show (2 : K) * a = a + a by ring, add_smul]; exact add_eq_zero_iff_eq_neg.mpr hf
  exact (smul_eq_zero.mp h2a).resolve_left (mul_ne_zero (NeZero.ne (2 : K)) ha)

include P in
/-- Over a separably closed field with $2 \neq 0$, every finite-dimensional polarized quadratic
space admits a spanning pairwise orthogonal list of length $\dim_K V$ with norms $-1$. -/
theorem exists_list_pairwise_isOrtho_norm_eq_neg_one [IsSepClosed K] [NeZero (2 : K)]
    [FiniteDimensional K V] :
    ∃ l : List V, l.Pairwise Q.IsOrtho ∧ l.length = finrank K V ∧
      Submodule.span K {x : V | x ∈ l} = ⊤ ∧ ∀ x ∈ l, Q x = -1 := by
  have : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  obtain ⟨b, hortho, haniso⟩ :=
    (SpinPolarizationData.nondegenerate P
      ((isUnit_of_invertible (2 : K)).isSMulRegular K)).exists_orthogonal_basis
  have hscale : ∀ i, ∃ c : K, c ≠ 0 ∧ Q (c • b i) = -1 := fun i ↦ by
    obtain ⟨c, hc⟩ := IsSepClosed.isSquare (-(Q (b i))⁻¹)
    exact ⟨c, fun hc0 ↦ inv_ne_zero (haniso i) (neg_eq_zero.mp (by rw [hc, hc0, mul_zero])),
      by rw [QuadraticMap.map_smul, smul_eq_mul, ← hc, neg_mul, inv_mul_cancel₀ (haniso i)]⟩
  choose c hc0 hQc using hscale
  let b' : Fin (finrank K V) → V := fun i ↦ c i • b i
  refine ⟨List.ofFn b', List.pairwise_ofFn.mpr fun i j hij ↦ ?_, List.length_ofFn, ?_, ?_⟩
  · rw [← QuadraticMap.isOrtho_polarBilin]
    simp only [b', map_smul, LinearMap.smul_apply,
      QuadraticMap.isOrtho_polarBilin.mpr (hortho i j (Fin.ne_of_lt hij)), smul_zero]
  · rw [show {x : V | x ∈ List.ofFn b'} = Set.range b' by ext; simp,
      eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [show b i = (c i)⁻¹ • b' i by simp [b', inv_smul_smul₀ (hc0 i)]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hQc i

/-- Over a separably closed field with $2 \neq 0$, the space of $\mathrm{Pin}(Q)$-intertwiners
between $\rho_{\mathrm{Pin}, P}$ and $\rho_{\mathrm{Pin}, P^-}$ in odd dimension is subsingleton. -/
theorem subsingleton_intertwiningMap_pinRep_negLineCoordinate_of_odd
    [IsSepClosed K] [NeZero (2 : K)] [FiniteDimensional K V] (hodd : Odd (finrank K V)) :
    Subsingleton (Representation.IntertwiningMap (pinRep Q P) (pinRep Q P.negLineCoordinate)) := by
  obtain ⟨l, hl, hlen, hspan, hQl⟩ := exists_list_pairwise_isOrtho_norm_eq_neg_one P
  have hlenOdd : Odd l.length := hlen ▸ hodd
  exact ⟨fun f g ↦ by
    rw [P.intertwiningMap_pinRep_negLineCoordinate_eq_zero_of_list hl hlenOdd hspan hQl f,
      P.intertwiningMap_pinRep_negLineCoordinate_eq_zero_of_list hl hlenOdd hspan hQl g]⟩

/-- Over a separably closed field with $2 \neq 0$, $\rho_{\mathrm{Pin}, P}$ and
$\rho_{\mathrm{Pin}, P^-}$ are inequivalent in odd dimension. -/
theorem isEmpty_equiv_pinRep_negLineCoordinate_of_odd
    [IsSepClosed K] [NeZero (2 : K)] [FiniteDimensional K V] (hodd : Odd (finrank K V)) :
    IsEmpty ((pinRep Q P).Equiv (pinRep Q P.negLineCoordinate)) := by
  obtain ⟨l, hl, hlen, hspan, hQl⟩ := exists_list_pairwise_isOrtho_norm_eq_neg_one P
  refine ⟨fun e ↦ one_ne_zero (α := ExteriorAlgebra K P.W) (e.injective ?_)⟩
  have hzero := P.intertwiningMap_pinRep_negLineCoordinate_eq_zero_of_list hl (hlen ▸ hodd) hspan
    hQl e.toIntertwiningMap
  have happ := DFunLike.congr_fun hzero (1 : ExteriorAlgebra K P.W)
  simp only [Representation.Equiv.coe_toIntertwiningMap, Representation.IntertwiningMap.coe_zero,
    Pi.zero_apply] at happ
  exact happ.trans (map_zero e).symm

/-- Over a separably closed field with $2 \neq 0$, $\rho_{\mathrm{Pin}, P}$ is not equivalent to its
parity-sign twist $\varepsilon_Q \otimes \rho_{\mathrm{Pin}, P}$ in odd dimension. -/
theorem isEmpty_equiv_pinRep_charTwist_of_odd
    [IsSepClosed K] [NeZero (2 : K)] [FiniteDimensional K V] (hodd : Odd (finrank K V)) :
    have : Nontrivial (CliffordAlgebra Q) := nontrivial_cliffordAlgebra_of_spinPolarizationData P
    IsEmpty ((pinRep Q P).Equiv
      (Representation.charTwist (pinSignChar Q) (pinRep Q P))) := by
  have : Nontrivial (CliffordAlgebra Q) := nontrivial_cliffordAlgebra_of_spinPolarizationData P
  exact ⟨fun e ↦ (P.isEmpty_equiv_pinRep_negLineCoordinate_of_odd hodd).false
    (e.trans P.pinRepEquivCharTwistNegLineCoordinate.symm)⟩

end OddField

end SpinPolarizationData

section Witnesses

private def splitEvenNormNegOneVec : SplitEvenSpace ℚ 1 := (LinearMap.proj 0, Pi.single 0 (-1))

private theorem splitEvenForm_normNegOneVec : splitEvenForm ℚ 1 splitEvenNormNegOneVec = -1 := by
  simp [splitEvenNormNegOneVec]

/-- Non-vacuity and separation witness for `CliffordAlgebra.pinParityHom` and
`CliffordAlgebra.pinSignChar` on `SplitEvenSpace ℚ 1`. -/
theorem exists_pinParityHom_and_pinSignChar_separation :
    have : Nontrivial (CliffordAlgebra (splitEvenForm ℚ 1)) :=
      nontrivial_cliffordAlgebra_of_spinPolarizationData (splitEvenPolarization ℚ 1)
    (∃ g : pinGroup (splitEvenForm ℚ 1),
      pinParityHom (splitEvenForm ℚ 1) g = Multiplicative.ofAdd 1 ∧
      pinSignChar (splitEvenForm ℚ 1) g = -1) ∧
    (∃ h : pinGroup (splitEvenForm ℚ 1),
      pinParityHom (splitEvenForm ℚ 1) h = 1 ∧
      pinSignChar (splitEvenForm ℚ 1) h = 1) := by
  have : Nontrivial (CliffordAlgebra (splitEvenForm ℚ 1)) :=
    nontrivial_cliffordAlgebra_of_spinPolarizationData (splitEvenPolarization ℚ 1)
  exact ⟨⟨⟨ι (splitEvenForm ℚ 1) splitEvenNormNegOneVec,
      ι_mem_pinGroup splitEvenForm_normNegOneVec⟩,
    pinParityHom_ι splitEvenForm_normNegOneVec, pinSignChar_ι splitEvenForm_normNegOneVec⟩,
    ⟨1, map_one _, map_one _⟩⟩

/-- Concrete non-vacuity witness for even-dimensional Pin irreducibility and self-twist equivalence
on `splitEvenPolarization K 2` over any separably closed field $K$ with $2 \neq 0$ (ambient
dimension $4$, spinor dimension $4$). -/
theorem splitEvenPolarization_pinRep_witness
    (K : Type*) [Field K] [IsSepClosed K] [NeZero (2 : K)] :
    let P := splitEvenPolarization K 2
    have : Nontrivial (CliffordAlgebra (splitEvenForm K 2)) :=
      nontrivial_cliffordAlgebra_of_spinPolarizationData P
    (pinRep (splitEvenForm K 2) P).IsIrreducible ∧
      Nonempty ((pinRep (splitEvenForm K 2) P).Equiv
        (Representation.charTwist (pinSignChar (splitEvenForm K 2))
          (pinRep (splitEvenForm K 2) P))) := by
  let P := splitEvenPolarization K 2
  have : Nontrivial (CliffordAlgebra (splitEvenForm K 2)) :=
    nontrivial_cliffordAlgebra_of_spinPolarizationData P
  exact ⟨P.isIrreducible_pinRep_of_line_eq_bot (splitEvenPolarization_line K 2),
    ⟨P.pinRepEquivCharTwist (splitEvenPolarization_line K 2)⟩⟩

/-- Concrete non-vacuity and separation witness for the odd-dimensional Pin doublet on
`splitOddPolarization K 1` over any separably closed field $K$ with $2 \neq 0$ (ambient dimension
$3$, spinor dimension $2$). -/
theorem splitOddPolarization_pinRep_witness
    (K : Type*) [Field K] [IsSepClosed K] [NeZero (2 : K)] :
    let P := splitOddPolarization K 1
    have : Nontrivial (CliffordAlgebra (splitOddForm K 1)) :=
      nontrivial_cliffordAlgebra_of_spinPolarizationData P
    (pinRep (splitOddForm K 1) P).IsIrreducible ∧
      (pinRep (splitOddForm K 1) P.negLineCoordinate).IsIrreducible ∧
      IsEmpty ((pinRep (splitOddForm K 1) P).Equiv
        (pinRep (splitOddForm K 1) P.negLineCoordinate)) ∧
      IsEmpty ((pinRep (splitOddForm K 1) P).Equiv
        (Representation.charTwist (pinSignChar (splitOddForm K 1))
          (pinRep (splitOddForm K 1) P))) := by
  let P := splitOddPolarization K 1
  have : Nontrivial (CliffordAlgebra (splitOddForm K 1)) :=
    nontrivial_cliffordAlgebra_of_spinPolarizationData P
  have hodd : Odd (finrank K (SplitOddSpace K 1)) := ⟨1, by
    rw [finrank_prod, finrank_prod, Module.finrank_self, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun]
    rfl⟩
  exact ⟨P.isIrreducible_pinRep_of_odd hodd,
    P.isIrreducible_pinRep_negLineCoordinate_of_odd hodd,
    P.isEmpty_equiv_pinRep_negLineCoordinate_of_odd hodd,
    P.isEmpty_equiv_pinRep_charTwist_of_odd hodd⟩

end Witnesses

end TauCeti
