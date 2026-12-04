module

public import PaperLib.GroupTheory.ExteriorPower.Wedge3

/-!
# Relative Pair-Unit and Fibered Pair-Unit Groups

This module formalizes relative pair-unit subgroups and fibered pair-unit subgroups associated to
ideals in commutative rings, together with their induced difference homomorphisms and transport
equivalences on multiplicative third exterior powers (`Wedge3`, `UnitWedge3`):

1. **Relative pair-unit groups**: for an ideal $I \subseteq A$, the subgroup `Ideal.pairUnits I`
   ($P(A, I) \subseteq A^\times \times A^\times$) of pairs of units congruent modulo $I$, equipped
   with projections `Ideal.pairUnitsFst` and `Ideal.pairUnitsSnd`, diagonal embedding
   `Ideal.pairUnitsDiag`, swap involution `Ideal.pairUnitsSwap`, and third exterior-power difference
   homomorphism `Ideal.pairUnitsDiffHom` satisfying diagonal vanishing, swap anti-symmetry, and
   cocycle transitivity `Ideal.pairUnitsDiffHom_trans`.
2. **Fibered pair-unit groups and exterior transport**: for ideals $J \subseteq B$ and
   $J' \subseteq C$ linked by a quotient ring isomorphism $\chi : B / J \simeq+* C / J'$, the
   subgroup `Ideal.fiberedPairUnits J J' χ` ($P(B, C; \chi) \subseteq B^\times \times C^\times$),
   projections `Ideal.fiberedPairUnitsFst` and `Ideal.fiberedPairUnitsSnd`, and additive transport
   equivalence `Ideal.fiberedPairUnitsTransportEquiv : UnitWedge3 B ≃+ UnitWedge3 C` when the
   induced exterior-power projections are bijective.
3. **Lifting ring equivalences**: the predicate `Ideal.IsLiftingRingEquiv J J' χ χLift` expressing
   that $\tilde{\chi} : S' \simeq+* S$ lifts $\chi : S / J \simeq+* S' / J'$, its congruence
   characterization, reflexivity, symmetry, transitivity, compatibility with `Ideal.quotientEquiv`,
   and the canonical multiplicative isomorphism
   `Ideal.fiberedPairUnitsMulEquiv : fiberedPairUnits J J' χ ≃* pairUnits J`.

## Main declarations

- `Ideal.pairUnits`, `Ideal.pairUnitsFst`, `Ideal.pairUnitsSnd`, `Ideal.pairUnitsDiag`,
  `Ideal.pairUnitsSwap`, `Ideal.pairUnitsDiffHom`, `Ideal.pairUnitsDiffHom_trans`: relative
  pair-unit subgroup $P(A, I)$ and its $\Lambda^3$-difference homomorphism $\partial_I$.
- `Ideal.fiberedPairUnits`, `Ideal.fiberedPairUnitsFst`, `Ideal.fiberedPairUnitsSnd`,
  `Ideal.fiberedPairUnitsTransportEquiv`: fibered pair-unit subgroup $P(B, C; \chi)$ and exterior
  transport isomorphism $\Lambda^3 B^\times \simeq+ \Lambda^3 C^\times$.
- `Ideal.IsLiftingRingEquiv`, `Ideal.isLiftingRingEquiv_quotientEquiv`,
  `Ideal.fiberedPairUnitsMulEquiv`: lifting ring isomorphisms and induced isomorphism
  $P(S, S'; \chi) \simeq* P(S, J)$.
-/

@[expose] public section

namespace Ideal

section PairUnits

variable {A : Type*} [CommRing A] (I : Ideal A)

/-- For an ideal $I$ in a commutative ring $A$, the pair-unit subgroup
$P(A, I) = \{(u_1, u_2) \in A^\times \times A^\times \mid u_1 - u_2 \in I\}$. -/
def pairUnits : Subgroup (Aˣ × Aˣ) where
  carrier := {p : Aˣ × Aˣ | (p.1 : A) - (p.2 : A) ∈ I}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a.1 : A) * (b.1 : A) - (a.2 : A) * (b.2 : A) ∈ I
    have hEq : (a.1 : A) * (b.1 : A) - (a.2 : A) * (b.2 : A) =
        (a.1 : A) * ((b.1 : A) - (b.2 : A)) + ((a.1 : A) - (a.2 : A)) * (b.2 : A) := by ring
    rw [hEq]
    exact I.add_mem (I.mul_mem_left _ hb) (I.mul_mem_right _ ha)
  inv_mem' {a} ha := by
    change ((a.1⁻¹ : Aˣ) : A) - ((a.2⁻¹ : Aˣ) : A) ∈ I
    have hEq : ((a.1⁻¹ : Aˣ) : A) - ((a.2⁻¹ : Aˣ) : A) =
        -(((a.1⁻¹ : Aˣ) : A) * ((a.2⁻¹ : Aˣ) : A) * ((a.1 : A) - (a.2 : A))) := by
      calc ((a.1⁻¹ : Aˣ) : A) - ((a.2⁻¹ : Aˣ) : A)
        _ = ((a.1⁻¹ : Aˣ) : A) * ((a.2 : A) * ((a.2⁻¹ : Aˣ) : A)) -
              (((a.1⁻¹ : Aˣ) : A) * (a.1 : A)) * ((a.2⁻¹ : Aˣ) : A) := by
            rw [a.1.inv_mul, a.2.mul_inv, mul_one, one_mul]
        _ = -(((a.1⁻¹ : Aˣ) : A) * ((a.2⁻¹ : Aˣ) : A) * ((a.1 : A) - (a.2 : A))) := by ring
    rw [hEq]
    exact I.neg_mem (I.mul_mem_left _ ha)

/-- Definitional carrier of `Ideal.pairUnits I`. -/
lemma pairUnits_def :
    (pairUnits I : Set (Aˣ × Aˣ)) = {p : Aˣ × Aˣ | (p.1 : A) - (p.2 : A) ∈ I} :=
  rfl

/-- Membership in the pair-unit subgroup $P(A, I)$ is characterized by $u_1 - u_2 \in I$. -/
@[simp, grind =]
theorem mem_pairUnits_iff {p : Aˣ × Aˣ} :
    p ∈ pairUnits I ↔ (p.1 : A) - (p.2 : A) ∈ I :=
  Iff.rfl

/-- First projection homomorphism $\pi_1 : P(A, I) \to* A^\times$. -/
def pairUnitsFst : pairUnits I →* Aˣ :=
  (MonoidHom.fst Aˣ Aˣ).comp (pairUnits I).subtype

/-- Definitional unfolding of `Ideal.pairUnitsFst`. -/
lemma pairUnitsFst_def : pairUnitsFst I = (MonoidHom.fst Aˣ Aˣ).comp (pairUnits I).subtype :=
  rfl

/-- Evaluation of the first projection $\pi_1 : P(A, I) \to* A^\times$ on $p \in P(A, I)$. -/
@[simp, grind =]
theorem pairUnitsFst_apply (p : pairUnits I) : pairUnitsFst I p = p.1.1 :=
  rfl

/-- Second projection homomorphism $\pi_2 : P(A, I) \to* A^\times$. -/
def pairUnitsSnd : pairUnits I →* Aˣ :=
  (MonoidHom.snd Aˣ Aˣ).comp (pairUnits I).subtype

/-- Definitional unfolding of `Ideal.pairUnitsSnd`. -/
lemma pairUnitsSnd_def : pairUnitsSnd I = (MonoidHom.snd Aˣ Aˣ).comp (pairUnits I).subtype :=
  rfl

/-- Evaluation of the second projection $\pi_2 : P(A, I) \to* A^\times$ on $p \in P(A, I)$. -/
@[simp, grind =]
theorem pairUnitsSnd_apply (p : pairUnits I) : pairUnitsSnd I p = p.1.2 :=
  rfl

/-- Diagonal embedding $\Delta : A^\times \to* P(A, I)$ sending $u \mapsto (u, u)$. -/
def pairUnitsDiag : Aˣ →* pairUnits I where
  toFun u := ⟨(u, u), by simp⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional evaluation of `Ideal.pairUnitsDiag`. -/
lemma pairUnitsDiag_def (u : Aˣ) : pairUnitsDiag I u = ⟨(u, u), by simp⟩ :=
  rfl

/-- Underlying pair of units of `Ideal.pairUnitsDiag I u` equals $(u, u)$. -/
@[simp, grind =]
theorem coe_pairUnitsDiag (u : Aˣ) : ((pairUnitsDiag I u : pairUnits I) : Aˣ × Aˣ) = (u, u) :=
  rfl

/-- Symmetry involution $\sigma : P(A, I) \to* P(A, I)$ swapping $(u_1, u_2) \mapsto (u_2, u_1)$. -/
def pairUnitsSwap : pairUnits I →* pairUnits I where
  toFun p := ⟨(p.1.2, p.1.1), by
    have hp : (p.1.1 : A) - (p.1.2 : A) ∈ I := p.2
    have hNeg : (p.1.2 : A) - (p.1.1 : A) = -((p.1.1 : A) - (p.1.2 : A)) := by ring
    rw [mem_pairUnits_iff, hNeg]
    exact I.neg_mem hp⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional evaluation of `Ideal.pairUnitsSwap`. -/
lemma pairUnitsSwap_def (p : pairUnits I) :
    pairUnitsSwap I p = ⟨(p.1.2, p.1.1), (pairUnitsSwap I p).2⟩ :=
  rfl

/-- Underlying pair of units of `Ideal.pairUnitsSwap I p` equals $(p_2, p_1)$. -/
@[simp, grind =]
theorem coe_pairUnitsSwap (p : pairUnits I) :
    ((pairUnitsSwap I p : pairUnits I) : Aˣ × Aˣ) = (p.1.2, p.1.1) :=
  rfl

/-- The swap homomorphism $\sigma : P(A, I) \to* P(A, I)$ is an involution. -/
@[simp, grind =]
theorem pairUnitsSwap_swap (p : pairUnits I) : pairUnitsSwap I (pairUnitsSwap I p) = p := by
  ext : 1
  rfl

/-- Composing the swap involution $\sigma$ with itself gives the identity homomorphism on
$P(A, I)$. -/
@[simp, grind =]
theorem pairUnitsSwap_comp_self :
    (pairUnitsSwap I).comp (pairUnitsSwap I) = MonoidHom.id (pairUnits I) := by
  ext p : 2
  rfl

/-- Composing the first projection $\pi_1$ with the diagonal embedding $\Delta$ gives the identity
on $A^\times$. -/
@[simp, grind =]
theorem pairUnitsFst_comp_diag : (pairUnitsFst I).comp (pairUnitsDiag I) = MonoidHom.id Aˣ :=
  rfl

/-- Composing the second projection $\pi_2$ with the diagonal embedding $\Delta$ gives the identity
on $A^\times$. -/
@[simp, grind =]
theorem pairUnitsSnd_comp_diag : (pairUnitsSnd I).comp (pairUnitsDiag I) = MonoidHom.id Aˣ :=
  rfl

/-- Composing the first projection $\pi_1$ with the swap involution $\sigma$ on $P(A, I)$ yields
the second projection $\pi_2$. -/
@[simp, grind =]
theorem pairUnitsFst_comp_swap : (pairUnitsFst I).comp (pairUnitsSwap I) = pairUnitsSnd I :=
  rfl

/-- Composing the second projection $\pi_2$ with the swap involution $\sigma$ on $P(A, I)$ yields
the first projection $\pi_1$. -/
@[simp, grind =]
theorem pairUnitsSnd_comp_swap : (pairUnitsSnd I).comp (pairUnitsSwap I) = pairUnitsFst I :=
  rfl

/-- Difference homomorphism
$\partial_I = \Lambda^3 \pi_1 - \Lambda^3 \pi_2 : \Lambda^3 P(A, I) \to+ \Lambda^3 A^\times$. -/
def pairUnitsDiffHom : Wedge3 (pairUnits I) →+ UnitWedge3 A :=
  Wedge3.map (pairUnitsFst I) - Wedge3.map (pairUnitsSnd I)

/-- Definitional unfolding of `Ideal.pairUnitsDiffHom`. -/
lemma pairUnitsDiffHom_def :
    pairUnitsDiffHom I = Wedge3.map (pairUnitsFst I) - Wedge3.map (pairUnitsSnd I) :=
  rfl

/-- On a pure triple wedge $x \wedge y \wedge z \in \Lambda^3 P(A, I)$, the difference
homomorphism $\partial_I$ evaluates to
$\pi_1(x) \wedge \pi_1(y) \wedge \pi_1(z) - \pi_2(x) \wedge \pi_2(y) \wedge \pi_2(z)$. -/
@[simp, grind =]
theorem pairUnitsDiffHom_wedge3 (x y z : pairUnits I) :
    pairUnitsDiffHom I (wedge3 x y z) =
      wedge3 (pairUnitsFst I x) (pairUnitsFst I y) (pairUnitsFst I z) -
        wedge3 (pairUnitsSnd I x) (pairUnitsSnd I y) (pairUnitsSnd I z) :=
  rfl

/-- The difference homomorphism $\partial_I$ vanishes on the diagonal image of
$\Lambda^3 A^\times$. -/
@[simp, grind =]
theorem pairUnitsDiffHom_diag (x : UnitWedge3 A) :
    pairUnitsDiffHom I (Wedge3.map (pairUnitsDiag I) x) = 0 := by
  rw [pairUnitsDiffHom_def, AddMonoidHom.sub_apply, ← AddMonoidHom.comp_apply,
    ← Wedge3.map_comp, pairUnitsFst_comp_diag, ← AddMonoidHom.comp_apply,
    ← Wedge3.map_comp, pairUnitsSnd_comp_diag, sub_self]

/-- Composing $\partial_I$ with $\Lambda^3 \Delta$ gives the zero homomorphism
$\Lambda^3 A^\times \to+ \Lambda^3 A^\times$. -/
@[simp, grind =]
theorem pairUnitsDiffHom_comp_diag :
    (pairUnitsDiffHom I).comp (Wedge3.map (pairUnitsDiag I)) = 0 :=
  AddMonoidHom.ext (pairUnitsDiffHom_diag I)

/-- Swapping coordinates on $P(A, I)$ negates the difference homomorphism $\partial_I$. -/
@[simp, grind =]
theorem pairUnitsDiffHom_swap (x : Wedge3 (pairUnits I)) :
    pairUnitsDiffHom I (Wedge3.map (pairUnitsSwap I) x) = -pairUnitsDiffHom I x := by
  rw [pairUnitsDiffHom_def, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply,
    ← AddMonoidHom.comp_apply, ← Wedge3.map_comp, pairUnitsFst_comp_swap,
    ← AddMonoidHom.comp_apply, ← Wedge3.map_comp, pairUnitsSnd_comp_swap, neg_sub]

/-- Composing $\partial_I$ with $\Lambda^3 \sigma$ negates $\partial_I$ as an additive
homomorphism. -/
@[simp, grind =]
theorem pairUnitsDiffHom_comp_swap :
    (pairUnitsDiffHom I).comp (Wedge3.map (pairUnitsSwap I)) = -pairUnitsDiffHom I :=
  AddMonoidHom.ext (pairUnitsDiffHom_swap I)

/-- Cocycle transitivity identity for $\partial_I$ across compatible pair-unit homomorphisms
$g_{12}, g_{23}, g_{13} : H \to* P(A, I)$ from any commutative group $H$. -/
theorem pairUnitsDiffHom_trans {H : Type*} [CommGroup H] (g₁₂ g₂₃ g₁₃ : H →* pairUnits I)
    (h1 : (pairUnitsFst I).comp g₁₃ = (pairUnitsFst I).comp g₁₂)
    (h2 : (pairUnitsSnd I).comp g₁₂ = (pairUnitsFst I).comp g₂₃)
    (h3 : (pairUnitsSnd I).comp g₁₃ = (pairUnitsSnd I).comp g₂₃)
    (x : Wedge3 H) :
    pairUnitsDiffHom I (Wedge3.map g₁₃ x) =
      pairUnitsDiffHom I (Wedge3.map g₁₂ x) + pairUnitsDiffHom I (Wedge3.map g₂₃ x) := by
  rw [pairUnitsDiffHom_def, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply,
    AddMonoidHom.sub_apply]
  repeat rw [← AddMonoidHom.comp_apply, ← Wedge3.map_comp]
  rw [h1, h2, h3]
  abel

/-- Homomorphism-level cocycle transitivity identity
$\partial_I \circ \Lambda^3 g_{13} = \partial_I \circ \Lambda^3 g_{12} +
\partial_I \circ \Lambda^3 g_{23}$. -/
theorem pairUnitsDiffHom_comp_trans {H : Type*} [CommGroup H] (g₁₂ g₂₃ g₁₃ : H →* pairUnits I)
    (h1 : (pairUnitsFst I).comp g₁₃ = (pairUnitsFst I).comp g₁₂)
    (h2 : (pairUnitsSnd I).comp g₁₂ = (pairUnitsFst I).comp g₂₃)
    (h3 : (pairUnitsSnd I).comp g₁₃ = (pairUnitsSnd I).comp g₂₃) :
    (pairUnitsDiffHom I).comp (Wedge3.map g₁₃) =
      (pairUnitsDiffHom I).comp (Wedge3.map g₁₂) +
        (pairUnitsDiffHom I).comp (Wedge3.map g₂₃) :=
  AddMonoidHom.ext (pairUnitsDiffHom_trans I g₁₂ g₂₃ g₁₃ h1 h2 h3)

end PairUnits

section FiberedPairUnits

variable {B C : Type*} [CommRing B] [CommRing C]
  (J : Ideal B) (J' : Ideal C) (χ : B ⧸ J ≃+* C ⧸ J')

/-- Fibered pair-unit subgroup
$P(B, C; \chi) = \{(u, v) \in B^\times \times C^\times \mid \chi(u \bmod J) = v \bmod J'\}$. -/
def fiberedPairUnits : Subgroup (Bˣ × Cˣ) where
  carrier := {p : Bˣ × Cˣ | χ (Ideal.Quotient.mk J (p.1 : B)) = Ideal.Quotient.mk J' (p.2 : C)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change χ (Ideal.Quotient.mk J ((a.1 : B) * (b.1 : B))) =
      Ideal.Quotient.mk J' ((a.2 : C) * (b.2 : C))
    rw [map_mul, map_mul, map_mul]
    exact congrArg₂ (· * ·) ha hb
  inv_mem' {a} ha := by
    change χ (Ideal.Quotient.mk J (a.1⁻¹ : Bˣ)) = Ideal.Quotient.mk J' (a.2⁻¹ : Cˣ)
    have h1 : χ (Ideal.Quotient.mk J (a.1⁻¹ : Bˣ)) * Ideal.Quotient.mk J' (a.2 : C) = 1 := by
      rw [← ha, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
    have h2 : Ideal.Quotient.mk J' (a.2 : C) * Ideal.Quotient.mk J' (a.2⁻¹ : Cˣ) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    calc χ (Ideal.Quotient.mk J (a.1⁻¹ : Bˣ))
      _ = (χ (Ideal.Quotient.mk J (a.1⁻¹ : Bˣ)) * Ideal.Quotient.mk J' (a.2 : C)) *
            Ideal.Quotient.mk J' (a.2⁻¹ : Cˣ) := by rw [mul_assoc, h2, mul_one]
      _ = Ideal.Quotient.mk J' (a.2⁻¹ : Cˣ) := by rw [h1, one_mul]

/-- Definitional carrier of `Ideal.fiberedPairUnits J J' χ`. -/
lemma fiberedPairUnits_def :
    (fiberedPairUnits J J' χ : Set (Bˣ × Cˣ)) =
      {p : Bˣ × Cˣ | χ (Ideal.Quotient.mk J (p.1 : B)) = Ideal.Quotient.mk J' (p.2 : C)} :=
  rfl

/-- Membership in the fibered pair-unit subgroup $P(B, C; \chi)$ is characterized by
$\chi(u \bmod J) = v \bmod J'$. -/
@[simp, grind =]
theorem mem_fiberedPairUnits_iff {p : Bˣ × Cˣ} :
    p ∈ fiberedPairUnits J J' χ ↔
      χ (Ideal.Quotient.mk J (p.1 : B)) = Ideal.Quotient.mk J' (p.2 : C) :=
  Iff.rfl

/-- First projection homomorphism $\pi_1 : P(B, C; \chi) \to* B^\times$. -/
def fiberedPairUnitsFst : fiberedPairUnits J J' χ →* Bˣ :=
  (MonoidHom.fst Bˣ Cˣ).comp (fiberedPairUnits J J' χ).subtype

/-- Definitional unfolding of `Ideal.fiberedPairUnitsFst`. -/
lemma fiberedPairUnitsFst_def :
    fiberedPairUnitsFst J J' χ = (MonoidHom.fst Bˣ Cˣ).comp (fiberedPairUnits J J' χ).subtype :=
  rfl

/-- Evaluation of the first projection $\pi_1 : P(B, C; \chi) \to* B^\times$. -/
@[simp, grind =]
theorem fiberedPairUnitsFst_apply (p : fiberedPairUnits J J' χ) :
    fiberedPairUnitsFst J J' χ p = p.1.1 :=
  rfl

/-- Second projection homomorphism $\pi_2 : P(B, C; \chi) \to* C^\times$. -/
def fiberedPairUnitsSnd : fiberedPairUnits J J' χ →* Cˣ :=
  (MonoidHom.snd Bˣ Cˣ).comp (fiberedPairUnits J J' χ).subtype

/-- Definitional unfolding of `Ideal.fiberedPairUnitsSnd`. -/
lemma fiberedPairUnitsSnd_def :
    fiberedPairUnitsSnd J J' χ = (MonoidHom.snd Bˣ Cˣ).comp (fiberedPairUnits J J' χ).subtype :=
  rfl

/-- Evaluation of the second projection $\pi_2 : P(B, C; \chi) \to* C^\times$. -/
@[simp, grind =]
theorem fiberedPairUnitsSnd_apply (p : fiberedPairUnits J J' χ) :
    fiberedPairUnitsSnd J J' χ p = p.1.2 :=
  rfl

/-- Transport isomorphism
$(\Lambda^3 \pi_2) \circ (\Lambda^3 \pi_1)^{-1} : \Lambda^3 B^\times \simeq+ \Lambda^3 C^\times$
induced when both exterior-power projections on $P(B, C; \chi)$ are bijective. -/
noncomputable def fiberedPairUnitsTransportEquiv
    (hFst : Function.Bijective (Wedge3.map (fiberedPairUnitsFst J J' χ)))
    (hSnd : Function.Bijective (Wedge3.map (fiberedPairUnitsSnd J J' χ))) :
    UnitWedge3 B ≃+ UnitWedge3 C :=
  (AddEquiv.ofBijective (Wedge3.map (fiberedPairUnitsFst J J' χ)) hFst).symm.trans
    (AddEquiv.ofBijective (Wedge3.map (fiberedPairUnitsSnd J J' χ)) hSnd)

/-- Definitional unfolding of `Ideal.fiberedPairUnitsTransportEquiv`. -/
lemma fiberedPairUnitsTransportEquiv_def
    (hFst : Function.Bijective (Wedge3.map (fiberedPairUnitsFst J J' χ)))
    (hSnd : Function.Bijective (Wedge3.map (fiberedPairUnitsSnd J J' χ))) :
    fiberedPairUnitsTransportEquiv J J' χ hFst hSnd =
      (AddEquiv.ofBijective (Wedge3.map (fiberedPairUnitsFst J J' χ)) hFst).symm.trans
        (AddEquiv.ofBijective (Wedge3.map (fiberedPairUnitsSnd J J' χ)) hSnd) :=
  rfl

/-- Forward action of `Ideal.fiberedPairUnitsTransportEquiv` on an element in the image of
$\Lambda^3 \pi_1$. -/
@[simp, grind =]
theorem fiberedPairUnitsTransportEquiv_apply
    (hFst : Function.Bijective (Wedge3.map (fiberedPairUnitsFst J J' χ)))
    (hSnd : Function.Bijective (Wedge3.map (fiberedPairUnitsSnd J J' χ)))
    (x : Wedge3 (fiberedPairUnits J J' χ)) :
    fiberedPairUnitsTransportEquiv J J' χ hFst hSnd
        (Wedge3.map (fiberedPairUnitsFst J J' χ) x) =
      Wedge3.map (fiberedPairUnitsSnd J J' χ) x := by
  let e₁ := AddEquiv.ofBijective (Wedge3.map (fiberedPairUnitsFst J J' χ)) hFst
  have hx : Wedge3.map (fiberedPairUnitsFst J J' χ) x = e₁ x := rfl
  rw [fiberedPairUnitsTransportEquiv_def, hx, AddEquiv.trans_apply, e₁.symm_apply_apply]
  rfl

/-- Inverse action of `Ideal.fiberedPairUnitsTransportEquiv` on an element in the image of
$\Lambda^3 \pi_2$. -/
@[simp, grind =]
theorem fiberedPairUnitsTransportEquiv_symm_apply
    (hFst : Function.Bijective (Wedge3.map (fiberedPairUnitsFst J J' χ)))
    (hSnd : Function.Bijective (Wedge3.map (fiberedPairUnitsSnd J J' χ)))
    (x : Wedge3 (fiberedPairUnits J J' χ)) :
    (fiberedPairUnitsTransportEquiv J J' χ hFst hSnd).symm
        (Wedge3.map (fiberedPairUnitsSnd J J' χ) x) =
      Wedge3.map (fiberedPairUnitsFst J J' χ) x := by
  let e₂ := AddEquiv.ofBijective (Wedge3.map (fiberedPairUnitsSnd J J' χ)) hSnd
  have hx : Wedge3.map (fiberedPairUnitsSnd J J' χ) x = e₂ x := rfl
  rw [fiberedPairUnitsTransportEquiv_def, hx, AddEquiv.symm_trans_apply, AddEquiv.symm_symm,
    e₂.symm_apply_apply]
  rfl

end FiberedPairUnits

section LiftingRingEquivs

/-- For ideals $J \subseteq S$ and $J' \subseteq S'$ and a quotient ring isomorphism
$\chi : S / J \simeq+* S' / J'$, a ring isomorphism $\tilde{\chi} : S' \simeq+* S$ lifts $\chi$
if $\chi(\tilde{\chi}(a') \bmod J) = a' \bmod J'$ for all $a' \in S'$. -/
def IsLiftingRingEquiv {S S' : Type*} [CommRing S] [CommRing S'] (J : Ideal S) (J' : Ideal S')
    (χ : S ⧸ J ≃+* S' ⧸ J') (χLift : S' ≃+* S) : Prop :=
  ∀ a' : S', χ (Ideal.Quotient.mk J (χLift a')) = Ideal.Quotient.mk J' a'

/-- Definitional unfolding of `Ideal.IsLiftingRingEquiv`. -/
lemma isLiftingRingEquiv_def {S S' : Type*} [CommRing S] [CommRing S']
    (J : Ideal S) (J' : Ideal S') (χ : S ⧸ J ≃+* S' ⧸ J') (χLift : S' ≃+* S) :
    IsLiftingRingEquiv J J' χ χLift =
      ∀ a' : S', χ (Ideal.Quotient.mk J (χLift a')) = Ideal.Quotient.mk J' a' :=
  rfl

/-- Logical equivalence characterizing `Ideal.IsLiftingRingEquiv`. -/
@[simp, grind =]
theorem isLiftingRingEquiv_iff {S S' : Type*} [CommRing S] [CommRing S']
    (J : Ideal S) (J' : Ideal S') (χ : S ⧸ J ≃+* S' ⧸ J') (χLift : S' ≃+* S) :
    IsLiftingRingEquiv J J' χ χLift ↔
      ∀ a' : S', χ (Ideal.Quotient.mk J (χLift a')) = Ideal.Quotient.mk J' a' :=
  Iff.rfl

/-- Two-variable congruence characterization of a lifting ring isomorphism: for all $s \in S$ and
$s' \in S'$, $\chi(s \bmod J) = s' \bmod J'$ holds if and only if $s - \tilde{\chi}(s') \in J$. -/
theorem IsLiftingRingEquiv.mk_eq_iff {S S' : Type*} [CommRing S] [CommRing S'] {J : Ideal S}
    {J' : Ideal S'} {χ : S ⧸ J ≃+* S' ⧸ J'} {χLift : S' ≃+* S}
    (h : IsLiftingRingEquiv J J' χ χLift) (s : S) (s' : S') :
    χ (Ideal.Quotient.mk J s) = Ideal.Quotient.mk J' s' ↔ s - χLift s' ∈ J := by
  rw [← h s', χ.injective.eq_iff, Ideal.Quotient.eq]

/-- A ring isomorphism $\tilde{\chi} : S' \simeq+* S$ lifts $\chi : S / J \simeq+* S' / J'$ if
and only if $\chi(s \bmod J) = s' \bmod J' \leftrightarrow s - \tilde{\chi}(s') \in J$ for all
$s \in S$ and $s' \in S'$. -/
theorem isLiftingRingEquiv_iff_forall_mk_eq_iff {S S' : Type*} [CommRing S] [CommRing S']
    (J : Ideal S) (J' : Ideal S') (χ : S ⧸ J ≃+* S' ⧸ J') (χLift : S' ≃+* S) :
    IsLiftingRingEquiv J J' χ χLift ↔
      ∀ (s : S) (s' : S'),
        (χ (Ideal.Quotient.mk J s) = Ideal.Quotient.mk J' s' ↔ s - χLift s' ∈ J) :=
  ⟨fun h s s' ↦ h.mk_eq_iff s s', fun h a' ↦
    (h (χLift a') a').mpr (by rw [sub_self]; exact J.zero_mem)⟩

/-- Reflexivity of the lifting relation: the identity on $S$ lifts the identity on $S / J$. -/
theorem isLiftingRingEquiv_refl {S : Type*} [CommRing S] (J : Ideal S) :
    IsLiftingRingEquiv J J (RingEquiv.refl (S ⧸ J)) (RingEquiv.refl S) :=
  fun _ ↦ rfl

/-- Symmetry of the lifting relation: if $\tilde{\chi}$ lifts $\chi$, then $\tilde{\chi}^{-1}$
lifts $\chi^{-1}$. -/
theorem IsLiftingRingEquiv.symm {S S' : Type*} [CommRing S] [CommRing S'] {J : Ideal S}
    {J' : Ideal S'} {χ : S ⧸ J ≃+* S' ⧸ J'} {χLift : S' ≃+* S}
    (h : IsLiftingRingEquiv J J' χ χLift) : IsLiftingRingEquiv J' J χ.symm χLift.symm := by
  intro a
  have h1 := h (χLift.symm a)
  rw [RingEquiv.apply_symm_apply] at h1
  rw [← h1, RingEquiv.symm_apply_apply]

/-- Transitivity of the lifting relation for ring isomorphisms under composition. -/
theorem IsLiftingRingEquiv.trans {S₁ S₂ S₃ : Type*} [CommRing S₁] [CommRing S₂] [CommRing S₃]
    {J₁ : Ideal S₁} {J₂ : Ideal S₂} {J₃ : Ideal S₃} {χ₁₂ : S₁ ⧸ J₁ ≃+* S₂ ⧸ J₂}
    {χ₂₃ : S₂ ⧸ J₂ ≃+* S₃ ⧸ J₃} {χLift₁₂ : S₂ ≃+* S₁} {χLift₂₃ : S₃ ≃+* S₂}
    (h₁₂ : IsLiftingRingEquiv J₁ J₂ χ₁₂ χLift₁₂) (h₂₃ : IsLiftingRingEquiv J₂ J₃ χ₂₃ χLift₂₃) :
    IsLiftingRingEquiv J₁ J₃ (χ₁₂.trans χ₂₃) (χLift₂₃.trans χLift₁₂) := by
  intro a₃
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, h₁₂ (χLift₂₃ a₃), h₂₃ a₃]

/-- Any ring isomorphism $\tilde{\chi} : S' \simeq+* S$ mapping $J$ onto $J'$ under
$\tilde{\chi}^{-1}$ lifts the induced quotient ring isomorphism `Ideal.quotientEquiv`. -/
theorem isLiftingRingEquiv_quotientEquiv {S S' : Type*} [CommRing S] [CommRing S']
    (J : Ideal S) (J' : Ideal S') (χLift : S' ≃+* S)
    (hJJ' : J' = Ideal.map (χLift.symm : S →+* S') J) :
    IsLiftingRingEquiv J J' (Ideal.quotientEquiv J J' χLift.symm hJJ') χLift := by
  intro a'
  rw [Ideal.quotientEquiv_mk, RingEquiv.symm_apply_apply]

/-- Canonical multiplicative group isomorphism $P(S, S'; \chi) \simeq* P(S, J)$ induced by a
ring isomorphism $\tilde{\chi} : S' \simeq+* S$ lifting $\chi : S / J \simeq+* S' / J'$. -/
def fiberedPairUnitsMulEquiv {S S' : Type*} [CommRing S] [CommRing S'] (J : Ideal S)
    (J' : Ideal S') (χ : S ⧸ J ≃+* S' ⧸ J') (χLift : S' ≃+* S)
    (hlift : IsLiftingRingEquiv J J' χ χLift) :
    fiberedPairUnits J J' χ ≃* pairUnits J where
  toFun u := ⟨(u.1.1, Units.map χLift.toRingHom.toMonoidHom u.1.2),
    (hlift.mk_eq_iff (u.1.1 : S) (u.1.2 : S')).mp u.2⟩
  invFun v := ⟨(v.1.1, Units.map χLift.symm.toRingHom.toMonoidHom v.1.2), by
    rw [mem_fiberedPairUnits_iff, hlift.mk_eq_iff]
    have hCoe : χLift ((Units.map χLift.symm.toRingHom.toMonoidHom v.1.2 : S'ˣ) : S') =
        (v.1.2 : S) := χLift.apply_symm_apply (v.1.2 : S)
    rw [hCoe]
    exact v.2⟩
  left_inv u := by
    ext : 1
    refine Prod.ext rfl ?_
    ext
    exact χLift.symm_apply_apply (u.1.2 : S')
  right_inv v := by
    ext : 1
    refine Prod.ext rfl ?_
    ext
    exact χLift.apply_symm_apply (v.1.2 : S)
  map_mul' u₁ u₂ := by
    ext : 1
    exact Prod.ext rfl (map_mul (Units.map χLift.toRingHom.toMonoidHom) u₁.1.2 u₂.1.2)

/-- Definitional evaluation of `Ideal.fiberedPairUnitsMulEquiv`. -/
lemma fiberedPairUnitsMulEquiv_def {S S' : Type*} [CommRing S] [CommRing S'] (J : Ideal S)
    (J' : Ideal S') (χ : S ⧸ J ≃+* S' ⧸ J') (χLift : S' ≃+* S)
    (hlift : IsLiftingRingEquiv J J' χ χLift) (u : fiberedPairUnits J J' χ) :
    fiberedPairUnitsMulEquiv J J' χ χLift hlift u =
      ⟨(u.1.1, Units.map χLift.toRingHom.toMonoidHom u.1.2),
        (hlift.mk_eq_iff (u.1.1 : S) (u.1.2 : S')).mp u.2⟩ :=
  rfl

/-- Forward action of `Ideal.fiberedPairUnitsMulEquiv` on $(u, v) \in P(S, S'; \chi)$. -/
@[simp, grind =]
theorem fiberedPairUnitsMulEquiv_apply {S S' : Type*} [CommRing S] [CommRing S']
    (J : Ideal S) (J' : Ideal S') (χ : S ⧸ J ≃+* S' ⧸ J') (χLift : S' ≃+* S)
    (hlift : IsLiftingRingEquiv J J' χ χLift) (u : fiberedPairUnits J J' χ) :
    ((fiberedPairUnitsMulEquiv J J' χ χLift hlift u : pairUnits J) : Sˣ × Sˣ) =
      (u.1.1, Units.map χLift.toRingHom.toMonoidHom u.1.2) :=
  rfl

/-- Inverse action of `Ideal.fiberedPairUnitsMulEquiv` on $(u_1, u_2) \in P(S, J)$. -/
@[simp, grind =]
theorem fiberedPairUnitsMulEquiv_symm_apply {S S' : Type*} [CommRing S] [CommRing S']
    (J : Ideal S) (J' : Ideal S') (χ : S ⧸ J ≃+* S' ⧸ J') (χLift : S' ≃+* S)
    (hlift : IsLiftingRingEquiv J J' χ χLift) (v : pairUnits J) :
    (((fiberedPairUnitsMulEquiv J J' χ χLift hlift).symm v : fiberedPairUnits J J' χ) :
      Sˣ × S'ˣ) = (v.1.1, Units.map χLift.symm.toRingHom.toMonoidHom v.1.2) :=
  rfl

end LiftingRingEquivs

end Ideal
