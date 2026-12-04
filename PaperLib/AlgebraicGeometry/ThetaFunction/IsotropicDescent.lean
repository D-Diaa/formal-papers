module

public import PaperLib.AlgebraicGeometry.ThetaFunction.ThetaGroup

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel

/-!
# Isotropic Level Subgroups, Averaged Descent Sections, and Quotient Weil Functions

This module develops Mumford's isotropic descent theory for level subgroups of theta groups and
quotient Weil functions along odd-degree isogenies:

1. **Isotropic Level Subgroups (`AlgebraicGeometry.IsIsotropicSubgroup`)**:
   An additive subgroup $V \le A$ is isotropic for an alternating pairing $e$ if $e(P, Q) = 1$
   for all $P, Q \in V$. On any isotropic subgroup, the odd-level pairing $d_\ell(P, Q) =
   e_\ell(P, Q)^{(\ell+1)/2}$ vanishes identically, so a normal Weil set splits $V$ into a level
   subgroup `levelSubgroupHom : Multiplicative V →* ThetaGroup tr`.
2. **Averaged Descent Sections (`AlgebraicGeometry.averagedThetaSection`)**:
   The averaged section $\tilde{\theta} = \sum_{P \in V} \tilde{f}_P$ is invariant under the
   theta-group action of every $Q \in V$.
3. **Quotient Level-$2$ Weil Functions & Mumford Sign Characters**:
   Pulling back level-$2$ Weil functions along an odd-degree isogeny $\psi$ yields
   `quotientWeilPullback` $\eta_S^\ell T_S^*(\tilde{\theta}^2) / \tilde{\theta}^2$ with divisor
   identity `quotientWeilDivisor_identity`, cocycle transfer `quotientWeilPullback_cocycle_ratio`,
   normalization cocycle `quotientNormalizationCocycle_eq`, and Mumford's $4$-step $2$-torsion
   sign character chain `mumfordDivSign_chain_eq`.

## Main declarations

- `AlgebraicGeometry.IsIsotropicSubgroup`, `AlgebraicGeometry.levelSubgroupHom`: isotropic
  subgroups and level-subgroup splittings.
- `AlgebraicGeometry.averagedThetaSection`, `AlgebraicGeometry.averagedThetaSection_translate_mul`:
  averaged theta section and theta-group invariance.
- `AlgebraicGeometry.quotientWeilDivisor_identity`, `AlgebraicGeometry.quotientWeilPullback`,
  `AlgebraicGeometry.quotientWeilPullback_cocycle_ratio`,
  `AlgebraicGeometry.quotientNormalizationCocycle_eq`.
- `AlgebraicGeometry.mumfordDivSign`, `AlgebraicGeometry.mumfordDivSign_chain_eq`.
-/

public section

namespace AlgebraicGeometry

open scoped BigOperators

section IsotropicDescent

variable {A Abar F K R DivJ PicJ DivA PicA : Type*}
variable [AddCommGroup A] [AddCommGroup Abar] [CommGroup F] [CommGroup K] [CommRing R]
variable [AddCommGroup DivJ] [AddCommGroup PicJ] [AddCommGroup DivA] [AddCommGroup PicA]

/-- An additive subgroup `V ≤ A` is isotropic with respect to a pairing `e : A → A → K` if
`e(P, Q) = 1` for all `P, Q ∈ V`. -/
def IsIsotropicSubgroup (e : A → A → K) (V : AddSubgroup A) : Prop :=
  ∀ P ∈ V, ∀ Q ∈ V, e P Q = 1

/-- Unfolding identity for `IsIsotropicSubgroup`. -/
theorem isIsotropicSubgroup_def (e : A → A → K) (V : AddSubgroup A) :
    IsIsotropicSubgroup e V = (∀ P ∈ V, ∀ Q ∈ V, e P Q = 1) := (rfl)

@[simp, grind =]
lemma isIsotropicSubgroup_iff (e : A → A → K) (V : AddSubgroup A) :
    IsIsotropicSubgroup e V ↔ ∀ P ∈ V, ∀ Q ∈ V, e P Q = 1 := Iff.rfl

/-- On an isotropic subgroup `V`, the odd-level bilinear pairing `d_ℓ(P, Q) = e_ℓ(P, Q)^(m + 1)`
equals `1`. -/
theorem oddHalfExponentPairing_eq_one_of_mem_isotropic {e : A → A → K} {V : AddSubgroup A}
    (hV : IsIsotropicSubgroup e V) (halfExp : ℕ) {P Q : A} (hP : P ∈ V) (hQ : Q ∈ V) :
    oddHalfExponentPairing e halfExp P Q = 1 := by
  simp [oddHalfExponentPairing_apply, hV P hP Q hQ]

/-- A normal Weil set for a pairing trivial on `V` lifts `V` to a level subgroup of `ThetaGroup tr`
via the group homomorphism `P ↦ (P, f_P)`. -/
def levelSubgroupHom {tr : Multiplicative A →* MulAut F} {dN : A → A → F} {f : A → F}
    {V : AddSubgroup A} (hf : IsNormalWeilSet tr dN f)
    (hdV : ∀ P ∈ V, ∀ Q ∈ V, dN P Q = 1) :
    Multiplicative V →* ThetaGroup tr where
  toFun P := ⟨(Multiplicative.toAdd P : V).1, f (Multiplicative.toAdd P : V).1⟩
  map_one' := by
    have h0 := (isNormalWeilSet_iff tr dN f).mp hf 0 0
    rw [add_zero, ThetaGroup.tr_zero, hdV 0 V.zero_mem 0 V.zero_mem, one_mul] at h0
    have hf0 : f 0 = 1 := mul_left_cancel (h0.trans (mul_one (f 0)).symm)
    ext
    · rfl
    · exact hf0
  map_mul' P Q := by
    ext
    · rfl
    · simp only [ThetaGroup.mul_func]
      have hPQ : (Multiplicative.toAdd (P * Q) : V).1 =
          (Multiplicative.toAdd P : V).1 + (Multiplicative.toAdd Q : V).1 := rfl
      rw [hPQ, (isNormalWeilSet_iff tr dN f).mp hf _ _,
        hdV _ (Multiplicative.toAdd P : V).2 _ (Multiplicative.toAdd Q : V).2, one_mul]

@[simp, grind =]
lemma levelSubgroupHom_point {tr : Multiplicative A →* MulAut F} {dN : A → A → F} {f : A → F}
    {V : AddSubgroup A} (hf : IsNormalWeilSet tr dN f)
    (hdV : ∀ P ∈ V, ∀ Q ∈ V, dN P Q = 1) (P : Multiplicative V) :
    (levelSubgroupHom hf hdV P).point = (Multiplicative.toAdd P : V).1 := (rfl)

@[simp, grind =]
lemma levelSubgroupHom_func {tr : Multiplicative A →* MulAut F} {dN : A → A → F} {f : A → F}
    {V : AddSubgroup A} (hf : IsNormalWeilSet tr dN f)
    (hdV : ∀ P ∈ V, ∀ Q ∈ V, dN P Q = 1) (P : Multiplicative V) :
    (levelSubgroupHom hf hdV P).func = f (Multiplicative.toAdd P : V).1 := (rfl)

/-- The averaged theta section $\tilde{\theta} = \sum_{P \in V} \tilde{f}_P$ over a finite subgroup
`V ≤ A`. -/
def averagedThetaSection (V : AddSubgroup A) [Fintype V] (f : A → R) : R :=
  ∑ P : V, f P.1

/-- Unfolding identity for `averagedThetaSection`. -/
theorem averagedThetaSection_def (V : AddSubgroup A) [Fintype V] (f : A → R) :
    averagedThetaSection V f = ∑ P : V, f P.1 := (rfl)

@[simp, grind =]
lemma averagedThetaSection_apply (V : AddSubgroup A) [Fintype V] (f : A → R) :
    averagedThetaSection V f = ∑ P : V, f P.1 := (rfl)

/-- Invariance of the averaged theta section $\tilde{\theta} = \sum_{P \in V} \tilde{f}_P$ under
the theta-group action `(Q, \tilde{f}_Q) . \tilde{\theta} = \tilde{f}_Q * T_Q^* \tilde{\theta}`
for every `Q ∈ V`. -/
theorem averagedThetaSection_translate_mul (V : AddSubgroup A) [Fintype V]
    (trR : A → R →+* R) (f : A → R)
    (hsplit : ∀ Q ∈ V, ∀ P ∈ V, f Q * trR Q (f P) = f (Q + P))
    {Q : A} (hQ : Q ∈ V) :
    f Q * trR Q (averagedThetaSection V f) = averagedThetaSection V f := by
  simp only [averagedThetaSection_apply, map_sum, Finset.mul_sum]
  have hrewrite :
      ∑ P : V, f Q * trR Q (f P.1) = ∑ P : V, f ((⟨Q, hQ⟩ + P : V).1) :=
    Finset.sum_congr rfl fun P _ ↦ hsplit Q hQ P.1 P.2
  rw [hrewrite]
  exact Fintype.sum_equiv (Equiv.addLeft (⟨Q, hQ⟩ : V)) _ _ (fun _ ↦ rfl)

/-- Divisor-level identity for the quotient level-$2$ Weil function pullback
`η_S^ℓ * T_S^*(θ̃^2) / θ̃^2`:
`ℓ • (2 • T_S^* W - 2 • W) + T_S^*(2 • X - 2ℓ • W) - (2 • X - 2ℓ • W) = 2 • T_S^* X - 2 • X`. -/
theorem quotientWeilDivisor_identity (trDivS : DivJ →+ DivJ) (ℓ : ℤ) (W X : DivJ) :
    ℓ • ((2 : ℤ) • trDivS W - (2 : ℤ) • W) +
      trDivS ((2 : ℤ) • X - (2 * ℓ) • W) - ((2 : ℤ) • X - (2 * ℓ) • W) =
      (2 : ℤ) • trDivS X - (2 : ℤ) • X := by
  simp only [map_sub, map_zsmul, smul_sub, ← mul_smul]
  have hmul : ℓ * 2 = 2 * ℓ := mul_comm ℓ 2
  rw [hmul]
  abel

/-- The pulled-back level-$2$ Weil function `ψ^* g_{S̄} = η_S^ℓ * T_S^*(θ^2) / θ^2` on `J_𝒞`. -/
def quotientWeilPullback (tr : Multiplicative A →* MulAut F) (η : A → F)
    (ℓ : ℤ) (θ : F) (S : A) : F :=
  (η S) ^ ℓ * tr (Multiplicative.ofAdd S) (θ ^ 2) / θ ^ 2

/-- Unfolding identity for `quotientWeilPullback`. -/
theorem quotientWeilPullback_def (tr : Multiplicative A →* MulAut F) (η : A → F)
    (ℓ : ℤ) (θ : F) (S : A) :
    quotientWeilPullback tr η ℓ θ S =
      (η S) ^ ℓ * tr (Multiplicative.ofAdd S) (θ ^ 2) / θ ^ 2 := (rfl)

@[simp, grind =]
lemma quotientWeilPullback_apply (tr : Multiplicative A →* MulAut F) (η : A → F)
    (ℓ : ℤ) (θ : F) (S : A) :
    quotientWeilPullback tr η ℓ θ S =
      (η S) ^ ℓ * tr (Multiplicative.ofAdd S) (θ ^ 2) / θ ^ 2 := (rfl)

/-- Telescoping cancellation of `θ^2` in the cocycle ratio of `quotientWeilPullback`:
`d_{ψ^* g}(P, Q) = (d_η(P, Q))^ℓ`. -/
theorem quotientWeilPullback_cocycle_ratio (tr : Multiplicative A →* MulAut F)
    (η : A → F) (ℓ : ℤ) (θ : F) (P Q : A) :
    weilCocycleRatio tr (quotientWeilPullback tr η ℓ θ) P Q =
      (weilCocycleRatio tr η P Q) ^ ℓ := by
  simp only [weilCocycleRatio_apply, quotientWeilPullback_apply, map_div, map_mul, map_zpow,
    ThetaGroup.tr_add, div_zpow, mul_zpow]
  have h1 :
      (η P) ^ ℓ * tr (Multiplicative.ofAdd P) (θ ^ 2) / θ ^ 2 *
        ((tr (Multiplicative.ofAdd P) (η Q)) ^ ℓ *
          tr (Multiplicative.ofAdd P) (tr (Multiplicative.ofAdd Q) (θ ^ 2)) /
          tr (Multiplicative.ofAdd P) (θ ^ 2)) =
      ((η P) ^ ℓ * (tr (Multiplicative.ofAdd P) (η Q)) ^ ℓ *
        tr (Multiplicative.ofAdd P) (tr (Multiplicative.ofAdd Q) (θ ^ 2))) / θ ^ 2 := by
    rw [div_mul_div_comm]
    have hnum :
        (η P) ^ ℓ * tr (Multiplicative.ofAdd P) (θ ^ 2) *
          ((tr (Multiplicative.ofAdd P) (η Q)) ^ ℓ *
            tr (Multiplicative.ofAdd P) (tr (Multiplicative.ofAdd Q) (θ ^ 2))) =
        ((η P) ^ ℓ * (tr (Multiplicative.ofAdd P) (η Q)) ^ ℓ *
          tr (Multiplicative.ofAdd P) (tr (Multiplicative.ofAdd Q) (θ ^ 2))) *
          tr (Multiplicative.ofAdd P) (θ ^ 2) := by ac_rfl
    rw [hnum]
    exact mul_div_mul_right_eq_div _ _ _
  rw [h1, div_div_div_cancel_right]
  exact mul_div_mul_right_eq_div _ _ _

/-- Quotient Weil normalization cocycle formula: the normalization cocycle of `ψ^* g` equals
`d'(P, Q) * (η_{P+Q} / (η_P * T_P^* η_Q))^ℓ`. -/
theorem quotientNormalizationCocycle_eq (tr : Multiplicative A →* MulAut F)
    (d' : A → A → F) (η : A → F) (ℓ : ℤ) (θ : F) (P Q : A) :
    normalizationCocycle tr d' (quotientWeilPullback tr η ℓ θ) P Q =
      d' P Q * (η (P + Q) / (η P * tr (Multiplicative.ofAdd P) (η Q))) ^ ℓ := by
  rw [normalizationCocycle_eq_div, quotientWeilPullback_cocycle_ratio, weilCocycleRatio_apply,
    div_zpow, div_div_eq_mul_div, mul_div_assoc, div_zpow]

/-- Mumford's $2$-torsion sign character `e_*^{\mathcal{O}(D)}(S)` associated to a divisor class
map `cl : DivJ →+ PicJ` and a line-bundle pairing `ePic : X → PicJ →+ Additive K`. -/
def mumfordDivSign {X : Type*} (cl : DivJ →+ PicJ) (ePic : X → PicJ →+ Additive K)
    (D : DivJ) (S : X) : K :=
  Additive.toMul (ePic S (cl D))

/-- Unfolding identity for `mumfordDivSign`. -/
theorem mumfordDivSign_def {X : Type*} (cl : DivJ →+ PicJ) (ePic : X → PicJ →+ Additive K)
    (D : DivJ) (S : X) :
    mumfordDivSign cl ePic D S = Additive.toMul (ePic S (cl D)) := (rfl)

@[simp, grind =]
lemma mumfordDivSign_apply {X : Type*} (cl : DivJ →+ PicJ) (ePic : X → PicJ →+ Additive K)
    (D : DivJ) (S : X) :
    mumfordDivSign cl ePic D S = Additive.toMul (ePic S (cl D)) := (rfl)

theorem mumfordDivSign_zsmul {X : Type*} (cl : DivJ →+ PicJ) (ePic : X → PicJ →+ Additive K)
    (n : ℤ) (D : DivJ) (S : X) :
    mumfordDivSign cl ePic (n • D) S = (mumfordDivSign cl ePic D S) ^ n := by
  simp only [mumfordDivSign_apply, map_zsmul, toMul_zsmul]

/-- For odd `ℓ = 2m + 1` and a quadratic sign `e_*^{\mathcal{O}(W)}(S)^2 = 1`,
`e_*^{\mathcal{O}(\ell W)}(S) = e_*^{\mathcal{O}(W)}(S)`. -/
theorem mumfordDivSign_odd_zsmul_eq {X : Type*} (cl : DivJ →+ PicJ)
    (ePic : X → PicJ →+ Additive K)
    (m : ℤ) (W : DivJ) (S : X) (hsq : (mumfordDivSign cl ePic W S) ^ 2 = 1) :
    mumfordDivSign cl ePic ((2 * m + 1) • W) S = mumfordDivSign cl ePic W S := by
  rw [mumfordDivSign_zsmul, zpow_add, zpow_one, zpow_mul]
  have h2 : (mumfordDivSign cl ePic W S) ^ (2 : ℤ) = 1 := by
    simpa [zpow_ofNat] using hsq
  rw [h2, one_zpow, one_mul]

/-- Mumford's $4$-step $2$-torsion sign character chain along an odd-degree isogeny
`ψ : J_𝒞 →+ A`: `e_*^{\mathcal{O}(W)}(S) = e_*^{\mathcal{O}(ℓW)}(S) = e_*^{\mathcal{O}(X)}(S) =
e_*^{\mathcal{O}(Y)}(ψ(S))`. -/
theorem mumfordDivSign_chain_eq (clJ : DivJ →+ PicJ) (ePicJ : A → PicJ →+ Additive K)
    (clA : DivA →+ PicA) (ePicA : Abar → PicA →+ Additive K)
    (ψ : A →+ Abar) (psiDiv : DivA →+ DivJ) (psiPic : PicA →+ PicJ)
    (hcomm : ∀ D : DivA, clJ (psiDiv D) = psiPic (clA D))
    (hpull : ∀ (S : A) (L : PicA), ePicJ S (psiPic L) = ePicA (ψ S) L)
    (m : ℤ) (W X : DivJ) (Y : DivA) (S : A)
    (hsq : (mumfordDivSign clJ ePicJ W S) ^ 2 = 1)
    (hcl : clJ X = clJ ((2 * m + 1) • W))
    (hX : X = psiDiv Y) :
    mumfordDivSign clJ ePicJ W S = mumfordDivSign clA ePicA Y (ψ S) := by
  rw [← mumfordDivSign_odd_zsmul_eq clJ ePicJ m W S hsq]
  simp only [mumfordDivSign_apply, ← hcl, hX, hcomm, hpull]

end IsotropicDescent

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive and negative witnesses for `IsIsotropicSubgroup` on `(ZMod 3) × (ZMod 3)` under the
standard symplectic pairing. -/
theorem exists_nontrivial_isIsotropicSubgroup :
    ∃ (e : (ZMod 3 × ZMod 3) → (ZMod 3 × ZMod 3) → Multiplicative (ZMod 3))
      (V : AddSubgroup (ZMod 3 × ZMod 3)),
      V ≠ ⊥ ∧ V ≠ ⊤ ∧ IsIsotropicSubgroup e V ∧ ¬ IsIsotropicSubgroup e ⊤ := by
  let e : (ZMod 3 × ZMod 3) → (ZMod 3 × ZMod 3) → Multiplicative (ZMod 3) :=
    fun u v ↦ Multiplicative.ofAdd (u.1 * v.2 - u.2 * v.1)
  let V : AddSubgroup (ZMod 3 × ZMod 3) :=
    { carrier := {u | u.2 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        change a.2 + b.2 = 0
        have ha' : a.2 = 0 := ha
        have hb' : b.2 = 0 := hb
        simp [ha', hb']
      neg_mem' := fun {a} ha ↦ by
        change -a.2 = 0
        have ha' : a.2 = 0 := ha
        simp [ha'] }
  refine ⟨e, V, ?_, ?_, ?_, ?_⟩
  · intro hbot
    have hmem : ((1 : ZMod 3), (0 : ZMod 3)) ∈ V := rfl
    rw [hbot, AddSubgroup.mem_bot] at hmem
    have h1 : (1 : ZMod 3) = 0 := congrArg Prod.fst hmem
    exact one_ne_zero h1
  · intro htop
    have hmem : ((0 : ZMod 3), (1 : ZMod 3)) ∈ V := by rw [htop]; trivial
    exact one_ne_zero hmem
  · intro P hP Q hQ
    have hP0 : P.2 = 0 := hP
    have hQ0 : Q.2 = 0 := hQ
    change Multiplicative.ofAdd (P.1 * Q.2 - P.2 * Q.1) = 1
    rw [hP0, hQ0]
    simp
  · intro htop
    have h := htop (1, 0) trivial (0, 1) trivial
    have h' : (1 : ZMod 3) * 1 - 0 * 0 = 0 := Multiplicative.ofAdd.injective h
    norm_num at h'

end Witnesses

end AlgebraicGeometry
