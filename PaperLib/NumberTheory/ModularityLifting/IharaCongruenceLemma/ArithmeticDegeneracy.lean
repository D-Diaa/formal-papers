module

public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.SemidirectCocycle
public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.AmalgamatedCohomology
public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.TreeAmalgam
public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.CongruenceAmalgam
public import Mathlib.Tactic.LinearCombination

/-!
# Arithmetic Degeneracy Subgroup Amalgams and Euclidean Generation of $\mathrm{SL}_2(\mathbb{Z})$

Under standard Lean axioms, this module bridges the abstract pushout tree amalgams of
`TreeAmalgam` and `CongruenceAmalgam` to ambient subgroup amalgams inside
$\mathrm{SL}_2(\mathbb{Z}[1/\ell])$ and $\Gamma_1(N, \mathbb{Z}[1/\ell])$, establishes automatic
action compatibility for the Iwahori swap maps, and proves Euclidean generation of
$\mathrm{SL}_2(\mathbb{Z})$ by $S$ and $T$ together with the sharp $12$-torsion annihilation of
level-$1$ abelian $1$-cocycles and explicit mod-$2$ and mod-$3$ abelianization cocycles.

## Canonical references

- J.-P. Serre (1980), *Trees*, Springer Monographs in Mathematics, Chapter II, §1.4.
- Y. Ihara (1966), *On discrete subgroups of the two by two projective linear group over $p$-adic
  fields*, J. Math. Soc. Japan 18, 219–235.
- K. A. Ribet (1990), *On modular representations of
  $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ arising from modular forms*, Invent. Math. 100,
  431–476 (§3).
-/

@[expose] public section

open scoped MatrixGroups
open ModularityLifting.IharaCongruence.SemidirectCocycle
open ModularityLifting.IharaCongruence.AmalgamatedCohomology
open ModularityLifting.IharaCongruence.TreeAmalgam
open ModularityLifting.IharaCongruence.CongruenceAmalgam

namespace ModularityLifting.IharaCongruence.ArithmeticDegeneracy

/-! ### 1. Ambient Degeneracy Subgroups and Subgroup-Amalgam Bijections -/

section SubgroupAmalgamBridge

private theorem bijective_subgroupAmalgamToAmbient_of_equiv
    {H₀ Δ : Type*} {G : Bool → Type*} [Group H₀] [Group Δ] [∀ b, Group (G b)]
    (φ : ∀ b : Bool, H₀ →* G b) (F : Monoid.PushoutI φ →* Δ) (hF : Function.Bijective F)
    {H₁ H₂ : Subgroup Δ}
    (e₀ : G false ≃* H₁) (e₁ : G true ≃* H₂) (eInf : H₀ ≃* ↥(H₁ ⊓ H₂))
    (he₀ : ∀ g : G false, (e₀ g : Δ) = F (Monoid.PushoutI.of false g))
    (he₁ : ∀ g : G true, (e₁ g : Δ) = F (Monoid.PushoutI.of true g))
    (heInf : ∀ h : H₀, (eInf h : Δ) = F (Monoid.PushoutI.base φ h)) :
    Function.Bijective (subgroupAmalgamToAmbient H₁ H₂) := by
  let ψ := subgroupAmalgamDiagram H₁ H₂
  let toSubFun : ∀ b : Bool, G b →* Monoid.PushoutI ψ
    | false => (Monoid.PushoutI.of (φ := ψ) false).comp e₀.toMonoidHom
    | true => (Monoid.PushoutI.of (φ := ψ) true).comp e₁.toMonoidHom
  have hToCompat : ∀ b : Bool,
      (toSubFun b).comp (φ b) = (Monoid.PushoutI.base ψ).comp eInf.toMonoidHom := by
    intro b
    ext h
    cases b
    · change Monoid.PushoutI.of (φ := ψ) false (e₀ (φ false h)) =
        Monoid.PushoutI.base ψ (eInf h)
      have hsub : e₀ (φ false h) = ψ false (eInf h) := by
        apply Subtype.ext
        change (e₀ (φ false h) : Δ) = (eInf h : Δ)
        rw [he₀, Monoid.PushoutI.of_apply_eq_base, heInf]
      rw [hsub, Monoid.PushoutI.of_apply_eq_base]
    · change Monoid.PushoutI.of (φ := ψ) true (e₁ (φ true h)) =
        Monoid.PushoutI.base ψ (eInf h)
      have hsub : e₁ (φ true h) = ψ true (eInf h) := by
        apply Subtype.ext
        change (e₁ (φ true h) : Δ) = (eInf h : Δ)
        rw [he₁, Monoid.PushoutI.of_apply_eq_base, heInf]
      rw [hsub, Monoid.PushoutI.of_apply_eq_base]
  let toSub : Monoid.PushoutI φ →* Monoid.PushoutI ψ :=
    Monoid.PushoutI.lift toSubFun ((Monoid.PushoutI.base ψ).comp eInf.toMonoidHom) hToCompat
  let fromSubFun : ∀ b : Bool, TwoFactorFamily ↥H₁ ↥H₂ b →* Monoid.PushoutI φ
    | false => (Monoid.PushoutI.of (φ := φ) false).comp e₀.symm.toMonoidHom
    | true => (Monoid.PushoutI.of (φ := φ) true).comp e₁.symm.toMonoidHom
  have hFromCompat : ∀ b : Bool,
      (fromSubFun b).comp (ψ b) = (Monoid.PushoutI.base φ).comp eInf.symm.toMonoidHom := by
    intro b
    ext y
    cases b
    · let y₀ : ↥H₁ := ψ false y
      change Monoid.PushoutI.of (φ := φ) false (e₀.symm y₀) =
        Monoid.PushoutI.base φ (eInf.symm y)
      have hsub : e₀.symm y₀ = φ false (eInf.symm y) := by
        apply e₀.injective
        apply Subtype.ext
        rw [MulEquiv.apply_symm_apply, he₀, Monoid.PushoutI.of_apply_eq_base, ← heInf,
          MulEquiv.apply_symm_apply]
        rfl
      rw [hsub, Monoid.PushoutI.of_apply_eq_base]
    · let y₁ : ↥H₂ := ψ true y
      change Monoid.PushoutI.of (φ := φ) true (e₁.symm y₁) =
        Monoid.PushoutI.base φ (eInf.symm y)
      have hsub : e₁.symm y₁ = φ true (eInf.symm y) := by
        apply e₁.injective
        apply Subtype.ext
        rw [MulEquiv.apply_symm_apply, he₁, Monoid.PushoutI.of_apply_eq_base, ← heInf,
          MulEquiv.apply_symm_apply]
        rfl
      rw [hsub, Monoid.PushoutI.of_apply_eq_base]
  let fromSub : Monoid.PushoutI ψ →* Monoid.PushoutI φ :=
    Monoid.PushoutI.lift fromSubFun ((Monoid.PushoutI.base φ).comp eInf.symm.toMonoidHom)
      hFromCompat
  have hRightInv : toSub.comp fromSub = MonoidHom.id (Monoid.PushoutI ψ) := by
    refine Monoid.PushoutI.hom_ext_nonempty (fun b => ?_)
    ext x
    cases b
    · let x₀ : ↥H₁ := x
      change toSub (fromSub (Monoid.PushoutI.of false x)) = Monoid.PushoutI.of false x
      rw [Monoid.PushoutI.lift_of]
      change toSub (Monoid.PushoutI.of false (e₀.symm x₀)) = Monoid.PushoutI.of false x
      rw [Monoid.PushoutI.lift_of]
      exact congrArg (Monoid.PushoutI.of (φ := ψ) false) (e₀.apply_symm_apply x₀)
    · let x₁ : ↥H₂ := x
      change toSub (fromSub (Monoid.PushoutI.of true x)) = Monoid.PushoutI.of true x
      rw [Monoid.PushoutI.lift_of]
      change toSub (Monoid.PushoutI.of true (e₁.symm x₁)) = Monoid.PushoutI.of true x
      rw [Monoid.PushoutI.lift_of]
      exact congrArg (Monoid.PushoutI.of (φ := ψ) true) (e₁.apply_symm_apply x₁)
  have hCompF : (subgroupAmalgamToAmbient H₁ H₂).comp toSub = F := by
    refine Monoid.PushoutI.hom_ext_nonempty (fun b => ?_)
    ext g
    cases b
    · change subgroupAmalgamToAmbient H₁ H₂ (toSub (Monoid.PushoutI.of false g)) =
        F (Monoid.PushoutI.of false g)
      rw [Monoid.PushoutI.lift_of]
      change subgroupAmalgamToAmbient H₁ H₂ (Monoid.PushoutI.of false (e₀ g)) = _
      rw [subgroupAmalgamToAmbient_of_false]
      exact he₀ g
    · change subgroupAmalgamToAmbient H₁ H₂ (toSub (Monoid.PushoutI.of true g)) =
        F (Monoid.PushoutI.of true g)
      rw [Monoid.PushoutI.lift_of]
      change subgroupAmalgamToAmbient H₁ H₂ (Monoid.PushoutI.of true (e₁ g)) = _
      rw [subgroupAmalgamToAmbient_of_true]
      exact he₁ g
  have hSurjTo : Function.Surjective toSub := fun w =>
    ⟨fromSub w, DFunLike.congr_fun hRightInv w⟩
  constructor
  · intro w₁ w₂ hw
    obtain ⟨u₁, rfl⟩ := hSurjTo w₁
    obtain ⟨u₂, rfl⟩ := hSurjTo w₂
    have hFu : F u₁ = F u₂ := by
      rw [← DFunLike.congr_fun hCompF u₁, ← DFunLike.congr_fun hCompF u₂]
      exact hw
    exact congrArg toSub (hF.1 hFu)
  · intro δ
    obtain ⟨u, rfl⟩ := hF.2 δ
    exact ⟨toSub u, DFunLike.congr_fun hCompF u⟩

/-- Image subgroup of the standard degeneracy embedding
`SL(2, ℤ) ↪ SL(2, Localization.Away (ℓ : ℤ))`. -/
def sl2StdSubgroup (ℓ : ℕ) : Subgroup SL(2, Localization.Away (ℓ : ℤ)) :=
  (sl2StdEmb ℓ).range

/-- Image subgroup of the `α_ℓ`-conjugate degeneracy embedding
`SL(2, ℤ) ↪ SL(2, Localization.Away (ℓ : ℤ))`. -/
noncomputable def sl2ConjSubgroup (ℓ : ℕ) : Subgroup SL(2, Localization.Away (ℓ : ℤ)) :=
  (sl2ConjEmb ℓ).range

/-- Image subgroup of the level-`N` standard degeneracy embedding `Γ₁(N) ↪ Γ₁(N, ℤ[1/ℓ])`. -/
def gamma1StdSubgroup (N ℓ : ℕ) : Subgroup (Gamma1ZInv N ℓ) :=
  (gamma1StdEmb N ℓ).range

/-- Image subgroup of the level-`N` conjugate degeneracy embedding `Γ₁(N) ↪ Γ₁(N, ℤ[1/ℓ])`. -/
noncomputable def gamma1ConjSubgroup (N ℓ : ℕ) : Subgroup (Gamma1ZInv N ℓ) :=
  (gamma1ConjEmb N ℓ).range

@[simp]
theorem mem_sl2StdSubgroup_iff {ℓ : ℕ} {x : SL(2, Localization.Away (ℓ : ℤ))} :
    x ∈ sl2StdSubgroup ℓ ↔ x ∈ (sl2StdEmb ℓ).range :=
  Iff.rfl

@[simp]
theorem mem_sl2ConjSubgroup_iff {ℓ : ℕ} {x : SL(2, Localization.Away (ℓ : ℤ))} :
    x ∈ sl2ConjSubgroup ℓ ↔ x ∈ (sl2ConjEmb ℓ).range :=
  Iff.rfl

@[simp]
theorem mem_gamma1StdSubgroup_iff {N ℓ : ℕ} {x : Gamma1ZInv N ℓ} :
    x ∈ gamma1StdSubgroup N ℓ ↔ x ∈ (gamma1StdEmb N ℓ).range :=
  Iff.rfl

@[simp]
theorem mem_gamma1ConjSubgroup_iff {N ℓ : ℕ} {x : Gamma1ZInv N ℓ} :
    x ∈ gamma1ConjSubgroup N ℓ ↔ x ∈ (gamma1ConjEmb N ℓ).range :=
  Iff.rfl

/-- Group isomorphism `SL(2, ℤ) ≃* sl2StdSubgroup ℓ` for `ℓ ≠ 0`. -/
noncomputable def sl2StdSubgroupEquiv {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    SL(2, ℤ) ≃* sl2StdSubgroup ℓ :=
  MonoidHom.ofInjective (sl2StdEmb_injective hℓ)

/-- Group isomorphism `SL(2, ℤ) ≃* sl2ConjSubgroup ℓ` for `ℓ ≠ 0`. -/
noncomputable def sl2ConjSubgroupEquiv {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    SL(2, ℤ) ≃* sl2ConjSubgroup ℓ :=
  MonoidHom.ofInjective (sl2ConjEmb_injective hℓ)

theorem sl2StdSubgroup_inf_sl2ConjSubgroup {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    sl2StdSubgroup ℓ ⊓ sl2ConjSubgroup ℓ =
      ((sl2StdEmb ℓ).comp (CongruenceSubgroup.Gamma0 ℓ).subtype).range :=
  sl2StdEmb_range_inf_sl2ConjEmb_range hℓ

/-- Group isomorphism `Γ₀(ℓ) ≃* ↥(sl2StdSubgroup ℓ ⊓ sl2ConjSubgroup ℓ)` for `ℓ ≠ 0`. -/
noncomputable def sl2InfSubgroupEquiv {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    ↥(CongruenceSubgroup.Gamma0 ℓ) ≃* ↥(sl2StdSubgroup ℓ ⊓ sl2ConjSubgroup ℓ) :=
  (MonoidHom.ofInjective (f := (sl2StdEmb ℓ).comp (CongruenceSubgroup.Gamma0 ℓ).subtype)
    (fun _ _ h => Subtype.ext (sl2StdEmb_injective hℓ h))).trans
    (MulEquiv.subgroupCongr (sl2StdSubgroup_inf_sl2ConjSubgroup hℓ).symm)

@[simp]
theorem coe_sl2InfSubgroupEquiv {ℓ : ℕ} (hℓ : ℓ ≠ 0) (h : ↥(CongruenceSubgroup.Gamma0 ℓ)) :
    (sl2InfSubgroupEquiv hℓ h : SL(2, Localization.Away (ℓ : ℤ))) = sl2StdEmb ℓ h.1 :=
  rfl

theorem gamma1StdEmb_injective {N ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    Function.Injective (gamma1StdEmb N ℓ) := by
  intro g₁ g₂ h
  apply Subtype.ext
  exact sl2StdEmb_injective hℓ (congrArg Subtype.val h)

theorem gamma1ConjEmb_injective {N ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    Function.Injective (gamma1ConjEmb N ℓ) := by
  intro g₁ g₂ h
  apply Subtype.ext
  exact sl2ConjEmb_injective hℓ (congrArg Subtype.val h)

theorem gamma1StdSubgroup_inf_gamma1ConjSubgroup {N ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (hcop : Nat.Coprime N ℓ) :
    gamma1StdSubgroup N ℓ ⊓ gamma1ConjSubgroup N ℓ =
      ((gamma1StdEmb N ℓ).comp (gamma1InfIncl N ℓ)).range := by
  apply le_antisymm
  · rintro x ⟨⟨g₁, rfl⟩, ⟨g₂, hg₂⟩⟩
    have hsl2 :
        (gamma1StdEmb N ℓ g₁ : SL(2, Localization.Away (ℓ : ℤ))) ∈
          (sl2StdEmb ℓ).range ⊓ (sl2ConjEmb ℓ).range :=
      ⟨⟨g₁.1, rfl⟩, ⟨g₂.1, congrArg Subtype.val hg₂⟩⟩
    rw [sl2StdEmb_range_inf_sl2ConjEmb_range hℓ] at hsl2
    obtain ⟨h₀, hh₀⟩ := hsl2
    have hg₁_eq : h₀.1 = g₁.1 := sl2StdEmb_injective hℓ hh₀
    have hg₁_g0 : g₁.1 ∈ CongruenceSubgroup.Gamma0 ℓ := hg₁_eq ▸ h₀.2
    exact ⟨⟨g₁.1, ⟨g₁.2, hg₁_g0⟩⟩, rfl⟩
  · rintro _ ⟨h, rfl⟩
    refine ⟨⟨⟨h.1, h.2.1⟩, rfl⟩, ⟨gamma1SwapHom N ℓ hcop h, ?_⟩⟩
    apply Subtype.ext
    exact (sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom ℓ ⟨h.1, h.2.2⟩).symm

/-- Group isomorphism `Γ₁(N) ≃* gamma1StdSubgroup N ℓ` for `ℓ ≠ 0`. -/
noncomputable def gamma1StdSubgroupEquiv {N ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    ↥(CongruenceSubgroup.Gamma1 N) ≃* gamma1StdSubgroup N ℓ :=
  MonoidHom.ofInjective (gamma1StdEmb_injective hℓ)

/-- Group isomorphism `Γ₁(N) ≃* gamma1ConjSubgroup N ℓ` for `ℓ ≠ 0`. -/
noncomputable def gamma1ConjSubgroupEquiv {N ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    ↥(CongruenceSubgroup.Gamma1 N) ≃* gamma1ConjSubgroup N ℓ :=
  MonoidHom.ofInjective (gamma1ConjEmb_injective hℓ)

/-- Group isomorphism `Γ₁(N) ∩ Γ₀(ℓ) ≃* ↥(gamma1StdSubgroup N ℓ ⊓ gamma1ConjSubgroup N ℓ)`. -/
noncomputable def gamma1InfSubgroupEquiv {N ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (hcop : Nat.Coprime N ℓ) :
    ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) ≃*
      ↥(gamma1StdSubgroup N ℓ ⊓ gamma1ConjSubgroup N ℓ) :=
  (MonoidHom.ofInjective (f := (gamma1StdEmb N ℓ).comp (gamma1InfIncl N ℓ))
    (fun _ _ h => Subtype.ext (sl2StdEmb_injective hℓ (congrArg Subtype.val h)))).trans
    (MulEquiv.subgroupCongr (gamma1StdSubgroup_inf_gamma1ConjSubgroup hℓ hcop).symm)

@[simp]
theorem coe_gamma1InfSubgroupEquiv {N ℓ : ℕ} (hℓ : ℓ ≠ 0) (hcop : Nat.Coprime N ℓ)
    (h : ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ)) :
    (gamma1InfSubgroupEquiv hℓ hcop h : Gamma1ZInv N ℓ) =
      gamma1StdEmb N ℓ (gamma1InfIncl N ℓ h) :=
  rfl

/-- For every prime `ℓ`, `SL(2, ℤ[1/ℓ])` is canonically the subgroup amalgam of `sl2StdSubgroup ℓ`
and `sl2ConjSubgroup ℓ` over `Γ₀(ℓ)`. -/
theorem sl2_subgroupAmalgamToAmbient_bijective {ℓ : ℕ} (hℓ : Nat.Prime ℓ) :
    Function.Bijective (subgroupAmalgamToAmbient (sl2StdSubgroup ℓ) (sl2ConjSubgroup ℓ)) :=
  bijective_subgroupAmalgamToAmbient_of_equiv
    (sl2AmalgamDiagram ℓ) (amalgamToSl2ZInv ℓ) (amalgamToSl2ZInv_bijective hℓ)
    (sl2StdSubgroupEquiv hℓ.ne_zero) (sl2ConjSubgroupEquiv hℓ.ne_zero)
    (sl2InfSubgroupEquiv hℓ.ne_zero)
    (fun g => (amalgamToSl2ZInv_of_false ℓ g).symm)
    (fun g => (amalgamToSl2ZInv_of_true ℓ g).symm)
    (fun h => (amalgamToSl2ZInv_base ℓ h).symm)

/-- For every prime `ℓ` coprime to `N`, `Γ₁(N, ℤ[1/ℓ])` is canonically the subgroup amalgam of
`gamma1StdSubgroup N ℓ` and `gamma1ConjSubgroup N ℓ` over `Γ₁(N) ∩ Γ₀(ℓ)`. -/
theorem gamma1_subgroupAmalgamToAmbient_bijective {N ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (hcop : Nat.Coprime N ℓ) :
    Function.Bijective
      (subgroupAmalgamToAmbient (gamma1StdSubgroup N ℓ) (gamma1ConjSubgroup N ℓ)) :=
  bijective_subgroupAmalgamToAmbient_of_equiv
    (gamma1AmalgamDiagram N ℓ hcop) (amalgamToGamma1ZInv N ℓ hcop)
    (amalgamToGamma1ZInv_bijective hℓ hcop)
    (gamma1StdSubgroupEquiv hℓ.ne_zero) (gamma1ConjSubgroupEquiv hℓ.ne_zero)
    (gamma1InfSubgroupEquiv hℓ.ne_zero hcop)
    (fun g => (amalgamToGamma1ZInv_of_false N ℓ hcop g).symm)
    (fun g => (amalgamToGamma1ZInv_of_true N ℓ hcop g).symm)
    (fun h => (amalgamToGamma1ZInv_base N ℓ hcop h).symm)

/-- Concrete level-`1` subgroup-amalgam and equivalence witness 1 at `ℓ = 2`. -/
theorem sl2_subgroupAmalgam_witness_two :
    Function.Bijective (subgroupAmalgamToAmbient (sl2StdSubgroup 2) (sl2ConjSubgroup 2)) ∧
      (sl2StdSubgroupEquiv (by decide : 2 ≠ 0) ModularGroup.S :
          SL(2, Localization.Away (2 : ℤ))) = sl2StdEmb 2 ModularGroup.S ∧
      (sl2ConjSubgroupEquiv (by decide : 2 ≠ 0) ModularGroup.T :
          SL(2, Localization.Away (2 : ℤ))) = sl2ConjEmb 2 ModularGroup.T ∧
      (sl2InfSubgroupEquiv (by decide : 2 ≠ 0) 1 :
          SL(2, Localization.Away (2 : ℤ))) = 1 :=
  ⟨sl2_subgroupAmalgamToAmbient_bijective Nat.prime_two, rfl, rfl, map_one (sl2StdEmb 2)⟩

/-- Concrete level-`1` subgroup-amalgam and equivalence witness 2 at `ℓ = 3`. -/
theorem sl2_subgroupAmalgam_witness_three :
    Function.Bijective (subgroupAmalgamToAmbient (sl2StdSubgroup 3) (sl2ConjSubgroup 3)) ∧
      (sl2StdSubgroupEquiv (by decide : 3 ≠ 0) ModularGroup.S :
          SL(2, Localization.Away (3 : ℤ))) = sl2StdEmb 3 ModularGroup.S ∧
      (sl2ConjSubgroupEquiv (by decide : 3 ≠ 0) ModularGroup.T :
          SL(2, Localization.Away (3 : ℤ))) = sl2ConjEmb 3 ModularGroup.T ∧
      (sl2InfSubgroupEquiv (by decide : 3 ≠ 0) 1 :
          SL(2, Localization.Away (3 : ℤ))) = 1 :=
  ⟨sl2_subgroupAmalgamToAmbient_bijective Nat.prime_three, rfl, rfl, map_one (sl2StdEmb 3)⟩

/-- Concrete level-`N` subgroup-amalgam and equivalence witness 1 at `(N, ℓ) = (3, 2)`. -/
theorem gamma1_subgroupAmalgam_witness_three_two :
    Function.Bijective
      (subgroupAmalgamToAmbient (gamma1StdSubgroup 3 2) (gamma1ConjSubgroup 3 2)) ∧
      (gamma1StdSubgroupEquiv (N := 3) (by decide : 2 ≠ 0) 1 : Gamma1ZInv 3 2) = 1 ∧
      (gamma1ConjSubgroupEquiv (N := 3) (by decide : 2 ≠ 0) 1 : Gamma1ZInv 3 2) = 1 ∧
      (gamma1InfSubgroupEquiv (by decide : 2 ≠ 0) (by decide : Nat.Coprime 3 2) 1 :
          Gamma1ZInv 3 2) = 1 :=
  ⟨gamma1_subgroupAmalgamToAmbient_bijective Nat.prime_two (by decide),
    map_one (gamma1StdEmb 3 2), map_one (gamma1ConjEmb 3 2), map_one (gamma1StdEmb 3 2)⟩

/-- Concrete level-`N` subgroup-amalgam and equivalence witness 2 at `(N, ℓ) = (5, 3)`. -/
theorem gamma1_subgroupAmalgam_witness_five_three :
    Function.Bijective
      (subgroupAmalgamToAmbient (gamma1StdSubgroup 5 3) (gamma1ConjSubgroup 5 3)) ∧
      (gamma1StdSubgroupEquiv (N := 5) (by decide : 3 ≠ 0) 1 : Gamma1ZInv 5 3) = 1 ∧
      (gamma1ConjSubgroupEquiv (N := 5) (by decide : 3 ≠ 0) 1 : Gamma1ZInv 5 3) = 1 ∧
      (gamma1InfSubgroupEquiv (by decide : 3 ≠ 0) (by decide : Nat.Coprime 5 3) 1 :
          Gamma1ZInv 5 3) = 1 :=
  ⟨gamma1_subgroupAmalgamToAmbient_bijective Nat.prime_three (by decide),
    map_one (gamma1StdEmb 5 3), map_one (gamma1ConjEmb 5 3), map_one (gamma1StdEmb 5 3)⟩

/-- Automatic action compatibility of `gamma0SwapHom ℓ` whenever both `sl2StdEmb ℓ` and
`sl2ConjEmb ℓ` are action-compatible on `M`. -/
theorem compatibleAction_gamma0SwapHom (ℓ : ℕ) {M : Type*} [AddCommGroup M]
    [DistribMulAction SL(2, Localization.Away (ℓ : ℤ)) M]
    [DistribMulAction SL(2, ℤ) M]
    [CompatibleAction M (sl2StdEmb ℓ)] [CompatibleAction M (sl2ConjEmb ℓ)] :
    CompatibleAction M (gamma0SwapHom ℓ) where
  map_smul_compat h m := by
    rw [← CompatibleAction.map_smul_compat (f := sl2ConjEmb ℓ),
      ← sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom ℓ h,
      CompatibleAction.map_smul_compat (f := sl2StdEmb ℓ)]
    rfl

/-- Automatic action compatibility of `gamma1SwapHom N ℓ hcop` whenever `gamma1StdEmb`,
`gamma1ConjEmb`, and `gamma1InfIncl` are action-compatible on `M`. -/
theorem compatibleAction_gamma1SwapHom (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ) {M : Type*}
    [AddCommGroup M] [DistribMulAction ↥(Gamma1ZInv N ℓ) M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N) M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M]
    [CompatibleAction M (gamma1StdEmb N ℓ)] [CompatibleAction M (gamma1ConjEmb N ℓ)]
    [CompatibleAction M (gamma1InfIncl N ℓ)] :
    CompatibleAction M (gamma1SwapHom N ℓ hcop) where
  map_smul_compat h m := by
    have hEq :
        gamma1ConjEmb N ℓ (gamma1SwapHom N ℓ hcop h) =
          gamma1StdEmb N ℓ (gamma1InfIncl N ℓ h) := by
      apply Subtype.ext
      exact (sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom ℓ ⟨h.1, h.2.2⟩).symm
    rw [← CompatibleAction.map_smul_compat (f := gamma1ConjEmb N ℓ), hEq,
      CompatibleAction.map_smul_compat (f := gamma1StdEmb N ℓ),
      CompatibleAction.map_smul_compat (f := gamma1InfIncl N ℓ)]

/-- Transfers degree-`1` Mayer–Vietoris exactness from `Monoid.PushoutI φ` along a group
isomorphism `e : Monoid.PushoutI φ ≃* Δ` to concrete embeddings `i₀, i₁` into `Δ`. -/
theorem exact_signedRes_coprod_of_pushoutEquiv
    {R H₀ Δ : Type*} {G : Bool → Type*} {M : Type*} [CommRing R]
    [Group H₀] [Group Δ] [∀ b, Group (G b)] [AddCommGroup M] [Module R M]
    (φ : ∀ b : Bool, H₀ →* G b) (e : Monoid.PushoutI φ ≃* Δ)
    [DistribMulAction Δ M] [SMulCommClass Δ R M]
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    [DistribMulAction H₀ M] [SMulCommClass H₀ R M]
    (i₀ : G false →* Δ) (i₁ : G true →* Δ)
    [CompatibleAction M i₀] [CompatibleAction M i₁] [∀ b, CompatibleAction M (φ b)]
    (hi₀ : ∀ g : G false, e (Monoid.PushoutI.of false g) = i₀ g)
    (hi₁ : ∀ g : G true, e (Monoid.PushoutI.of true g) = i₁ g)
    (hcomp : ∀ h : H₀, i₀ (φ false h) = i₁ (φ true h)) :
    Function.Exact
      (LinearMap.prod (resH1 (k := R) (M := M) i₀) (-resH1 i₁))
      ((resH1 (φ false)).coprod (resH1 (φ true))) := by
  refine Function.Exact.of_comp_of_mem_range ?_ ?_
  · ext z
    obtain ⟨c, rfl⟩ := mkH1_surjective z
    change resH1 (φ false) (resH1 i₀ (mkH1 c)) + resH1 (φ true) (-resH1 i₁ (mkH1 c)) = 0
    rw [map_neg, resH1_mkH1, resH1_mkH1, resH1_mkH1, resH1_mkH1]
    have hEq : resCocycle (φ false) (resCocycle i₀ c) = resCocycle (φ true) (resCocycle i₁ c) :=
      OneCocycle.ext fun h => congrArg c (hcomp h)
    rw [hEq, add_neg_cancel]
  · rintro ⟨x₁, x₂⟩ hsum
    let _ : DistribMulAction (Monoid.PushoutI φ) M := DistribMulAction.compHom M e.toMonoidHom
    let _ : SMulCommClass (Monoid.PushoutI φ) R M := ⟨fun γ r m => smul_comm (e γ) r m⟩
    let _ : ∀ b : Bool, CompatibleAction M (Monoid.PushoutI.of (φ := φ) b) :=
      fun b => match b with
      | false => ⟨fun g m => by
          change e (Monoid.PushoutI.of false g) • m = g • m
          rw [hi₀]
          exact CompatibleAction.map_smul_compat g m⟩
      | true => ⟨fun g m => by
          change e (Monoid.PushoutI.of true g) • m = g • m
          rw [hi₁]
          exact CompatibleAction.map_smul_compat g m⟩
    let _ : CompatibleAction M e.toMonoidHom := ⟨fun _ _ => rfl⟩
    have hmv := (mayer_vietoris_amalgam_exact (k := R) (M := M) φ).2.2.2.2
    have hdiff : mvResDiffH1 (k := R) (M := M) φ (x₁, -x₂) = 0 := by
      rw [mvResDiffH1_apply, map_neg, sub_neg_eq_add]
      exact hsum
    obtain ⟨w, hw⟩ := (hmv (x₁, -x₂)).mp hdiff
    let z : CohomologyH1 R Δ M := (resH1LinearEquivOfMulEquiv (k := R) (M := M) e).symm w
    have hres_w : resH1 e.toMonoidHom z = w :=
      (resH1LinearEquivOfMulEquiv (k := R) (M := M) e).apply_symm_apply w
    refine ⟨z, ?_⟩
    obtain ⟨c, hc⟩ := mkH1_surjective z
    rw [← hc] at hres_w ⊢
    have hw_eq : mvResPairH1 φ (mkH1 (resCocycle e.toMonoidHom c)) = (x₁, -x₂) := by
      rw [← resH1_mkH1, hres_w, hw]
    have hw₁ : resH1 i₀ (mkH1 c) = x₁ := by
      have hfst :
          resH1 (Monoid.PushoutI.of (φ := φ) false) (mkH1 (resCocycle e.toMonoidHom c)) = x₁ :=
        congrArg Prod.fst hw_eq
      rw [resH1_mkH1] at hfst
      rw [← hfst, resH1_mkH1]
      exact congrArg mkH1 (OneCocycle.ext fun g => congrArg c (hi₀ g).symm)
    have hw₂ : resH1 i₁ (mkH1 c) = -x₂ := by
      have hsnd :
          resH1 (Monoid.PushoutI.of (φ := φ) true) (mkH1 (resCocycle e.toMonoidHom c)) = -x₂ :=
        congrArg Prod.snd hw_eq
      rw [resH1_mkH1] at hsnd
      rw [← hsnd, resH1_mkH1]
      exact congrArg mkH1 (OneCocycle.ext fun g => congrArg c (hi₁ g).symm)
    change (resH1 i₀ (mkH1 c), -resH1 i₁ (mkH1 c)) = (x₁, x₂)
    rw [hw₁, hw₂, neg_neg]

/-- Transports `iharaAbstractDegeneracyKernelEquiv` from ambient subgroups `H₁, H₂ ≤ Δ` along
factor group isomorphisms `e₁ : G₁ ≃* H₁`, `e₂ : G₂ ≃* H₂`, and `e₀ : G₀ ≃* ↥(H₁ ⊓ H₂)`. -/
noncomputable def transportDegeneracyKernelEquiv
    {R Δ G₀ G₁ G₂ M : Type*} [CommRing R] [Group Δ] [Group G₀] [Group G₁] [Group G₂]
    [AddCommGroup M] [Module R M]
    [DistribMulAction Δ M] [SMulCommClass Δ R M]
    [DistribMulAction G₀ M] [SMulCommClass G₀ R M]
    [DistribMulAction G₁ M] [SMulCommClass G₁ R M]
    [DistribMulAction G₂ M] [SMulCommClass G₂ R M]
    {H₁ H₂ : Subgroup Δ} (hamalg : Function.Bijective (subgroupAmalgamToAmbient H₁ H₂))
    (e₁ : G₁ ≃* H₁) (e₂ : G₂ ≃* H₂) (e₀ : G₀ ≃* ↥(H₁ ⊓ H₂))
    (i₁ : G₁ →* Δ) (i₂ : G₂ →* Δ) (j₁ : G₀ →* G₁) (j₂ : G₀ →* G₂)
    [CompatibleAction M i₁] [CompatibleAction M i₂]
    [CompatibleAction M j₁] [CompatibleAction M j₂]
    (hi₁ : ∀ g : G₁, (e₁ g : Δ) = i₁ g)
    (hi₂ : ∀ g : G₂, (e₂ g : Δ) = i₂ g)
    (hj₁ : ∀ h : G₀, (e₀ h : Δ) = i₁ (j₁ h))
    (hj₂ : ∀ h : G₀, (e₀ h : Δ) = i₂ (j₂ h))
    (hinv : InvariantsH0 R G₀ M ≤ InvariantsH0 R G₁ M) :
    LinearMap.ker ((resH1 (k := R) (M := M) j₁).coprod (resH1 j₂)) ≃ₗ[R]
      CohomologyH1 R Δ M := by
  let c₁ : CompatibleAction M e₁.toMonoidHom := ⟨fun g m => by
    change (e₁ g : Δ) • m = g • m
    rw [hi₁, CompatibleAction.map_smul_compat (f := i₁)]⟩
  let c₂ : CompatibleAction M e₂.toMonoidHom := ⟨fun g m => by
    change (e₂ g : Δ) • m = g • m
    rw [hi₂, CompatibleAction.map_smul_compat (f := i₂)]⟩
  let c₀ : CompatibleAction M e₀.toMonoidHom := ⟨fun h m => by
    change (e₀ h : Δ) • m = h • m
    rw [hj₁, CompatibleAction.map_smul_compat (f := i₁),
      CompatibleAction.map_smul_compat (f := j₁)]⟩
  have hinvSub : InvariantsH0 R ↥(H₁ ⊓ H₂) M = InvariantsH0 R H₁ M + InvariantsH0 R H₂ M := by
    refine le_antisymm ?_ (invariantsH0_add_le_inf H₁ H₂)
    intro m hm
    have hmG₀ : m ∈ InvariantsH0 R G₀ M := by
      rw [mem_invariantsH0_iff] at hm ⊢
      intro h
      exact (c₀.map_smul_compat h m).symm.trans (hm (e₀ h))
    have hmG₁ : m ∈ InvariantsH0 R G₁ M := hinv hmG₀
    have hmH₁ : m ∈ InvariantsH0 R H₁ M := by
      rw [mem_invariantsH0_iff] at hmG₁ ⊢
      intro x
      obtain ⟨g, rfl⟩ := e₁.surjective x
      exact (c₁.map_smul_compat g m).trans (hmG₁ g)
    exact Submodule.mem_sup_left hmH₁
  let eDom :
      (CohomologyH1 R H₁ M × CohomologyH1 R H₂ M) ≃ₗ[R]
        (CohomologyH1 R G₁ M × CohomologyH1 R G₂ M) :=
    (resH1LinearEquivOfMulEquiv (k := R) (M := M) e₁).prodCongr
      (resH1LinearEquivOfMulEquiv (k := R) (M := M) e₂)
  let eCod : CohomologyH1 R ↥(H₁ ⊓ H₂) M ≃ₗ[R] CohomologyH1 R G₀ M :=
    resH1LinearEquivOfMulEquiv (k := R) (M := M) e₀
  have hcomm : ∀ p : CohomologyH1 R H₁ M × CohomologyH1 R H₂ M,
      ((resH1 j₁).coprod (resH1 j₂)) (eDom p) = eCod (degeneracySumMap H₁ H₂ p) := by
    rintro ⟨p₁, p₂⟩
    obtain ⟨d₁, rfl⟩ := mkH1_surjective p₁
    obtain ⟨d₂, rfl⟩ := mkH1_surjective p₂
    change resH1 j₁ (resH1 e₁.toMonoidHom (mkH1 d₁)) +
        resH1 j₂ (resH1 e₂.toMonoidHom (mkH1 d₂)) =
      resH1 e₀.toMonoidHom (degeneracySumMap H₁ H₂ (mkH1 d₁, mkH1 d₂))
    rw [degeneracySumMap_apply, map_add, resH1_mkH1, resH1_mkH1, resH1_mkH1, resH1_mkH1,
      resH1_mkH1, resH1_mkH1]
    congr 1
    · refine congrArg mkH1 (OneCocycle.ext fun h => congrArg d₁ (Subtype.ext ?_))
      change (e₁ (j₁ h) : Δ) = (e₀ h : Δ)
      rw [hi₁, hj₁]
    · refine congrArg mkH1 (OneCocycle.ext fun h => congrArg d₂ (Subtype.ext ?_))
      change (e₂ (j₂ h) : Δ) = (e₀ h : Δ)
      rw [hi₂, hj₂]
  let kerEquiv : LinearMap.ker ((resH1 (k := R) (M := M) j₁).coprod (resH1 j₂)) ≃ₗ[R]
      LinearMap.ker (degeneracySumMap (k := R) (M := M) H₁ H₂) :=
    { toFun := fun x => ⟨eDom.symm x.1, by
        rw [LinearMap.mem_ker]
        apply eCod.injective
        rw [← hcomm, eDom.apply_symm_apply, x.2, map_zero]⟩
      invFun := fun y => ⟨eDom y.1, by
        rw [LinearMap.mem_ker, hcomm, y.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (eDom.symm.map_add x.1 y.1)
      map_smul' := fun r x => Subtype.ext (eDom.symm.map_smul r x.1)
      left_inv := fun x => Subtype.ext (eDom.apply_symm_apply x.1)
      right_inv := fun y => Subtype.ext (eDom.symm_apply_apply y.1) }
  exact kerEquiv.trans (iharaAbstractDegeneracyKernelEquiv hamalg hinvSub)

/-- Concrete producer 1 for `transportDegeneracyKernelEquiv` at `ℓ = 2` over `𝔽₅`. -/
theorem transportDegeneracyKernelEquiv_sl2_two_zero :
    transportDegeneracyKernelEquiv (R := ZMod 5) (M := TrivialActionModule (ZMod 5))
      (sl2_subgroupAmalgamToAmbient_bijective Nat.prime_two)
      (sl2StdSubgroupEquiv (by decide : 2 ≠ 0))
      (sl2ConjSubgroupEquiv (by decide : 2 ≠ 0))
      (sl2InfSubgroupEquiv (by decide : 2 ≠ 0))
      (sl2StdEmb 2) (sl2ConjEmb 2) (CongruenceSubgroup.Gamma0 2).subtype (gamma0SwapHom 2)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun h => sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom 2 h)
      (by
        rw [invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul,
          invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul])
      0 = 0 :=
  map_zero _

/-- Concrete producer 2 for `transportDegeneracyKernelEquiv` at `ℓ = 3` over `𝔽₇`. -/
theorem transportDegeneracyKernelEquiv_sl2_three_zero :
    transportDegeneracyKernelEquiv (R := ZMod 7) (M := TrivialActionModule (ZMod 7))
      (sl2_subgroupAmalgamToAmbient_bijective Nat.prime_three)
      (sl2StdSubgroupEquiv (by decide : 3 ≠ 0))
      (sl2ConjSubgroupEquiv (by decide : 3 ≠ 0))
      (sl2InfSubgroupEquiv (by decide : 3 ≠ 0))
      (sl2StdEmb 3) (sl2ConjEmb 3) (CongruenceSubgroup.Gamma0 3).subtype (gamma0SwapHom 3)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun h => sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom 3 h)
      (by
        rw [invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul,
          invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul])
      0 = 0 :=
  map_zero _

end SubgroupAmalgamBridge

/-! ### 2. Euclidean Generation of `SL(2, ℤ)` and Sharpness at `p = 2, 3` -/

section SL2ZGenerationAndSharpness

private theorem sl2_ext_entries {R : Type*} [CommRing R] {A B : SL(2, R)}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private theorem sl2Int_det (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  exact h

private theorem sl2Int_mul_00 (A B : SL(2, ℤ)) : (A * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by
  change (A.1 * B.1) 0 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2Int_mul_01 (A B : SL(2, ℤ)) : (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by
  change (A.1 * B.1) 0 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2Int_mul_10 (A B : SL(2, ℤ)) : (A * B) 1 0 = A 1 0 * B 0 0 + A 1 1 * B 1 0 := by
  change (A.1 * B.1) 1 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2Int_mul_11 (A B : SL(2, ℤ)) : (A * B) 1 1 = A 1 0 * B 0 1 + A 1 1 * B 1 1 := by
  change (A.1 * B.1) 1 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Euclidean Generation of `SL(2, ℤ)`**: `SL(2, ℤ)` is generated by `ModularGroup.S` and
`ModularGroup.T`. -/
theorem closure_modularS_modularT_eq_top :
    Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) = ⊤ := by
  let K := Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ))
  have hS : ModularGroup.S ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
  have hT : ModularGroup.T ∈ K :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  suffices hmain : ∀ n : ℕ, ∀ g : SL(2, ℤ), (g 1 0).natAbs = n → g ∈ K by
    rw [eq_top_iff]
    intro g _
    exact hmain (g 1 0).natAbs g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g hn
    by_cases hc : g 1 0 = 0
    · have hdet := sl2Int_det g
      rw [hc, mul_zero, sub_zero] at hdet
      rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨g 1 1, hdet⟩) with ha1 | ha_neg
      · have hd1 : g 1 1 = 1 := by linear_combination hdet - g 1 1 * ha1
        have hg_eq : g = ModularGroup.T ^ (g 0 1) := by
          apply sl2_ext_entries
          · rw [ModularGroup.coe_T_zpow]
            exact ha1
          · rw [ModularGroup.coe_T_zpow]
            rfl
          · rw [ModularGroup.coe_T_zpow]
            exact hc
          · rw [ModularGroup.coe_T_zpow]
            exact hd1
        rw [hg_eq]
        exact K.zpow_mem hT (g 0 1)
      · have hd_neg : g 1 1 = -1 := by linear_combination -hdet + g 1 1 * ha_neg
        have hg_eq : g = (ModularGroup.S * ModularGroup.S) * ModularGroup.T ^ (-g 0 1) := by
          apply sl2_ext_entries
          · rw [sl2Int_mul_00, sl2Int_mul_00, sl2Int_mul_01, ModularGroup.coe_S,
              ModularGroup.coe_T_zpow]
            simpa using ha_neg
          · rw [sl2Int_mul_01, sl2Int_mul_00, sl2Int_mul_01, ModularGroup.coe_S,
              ModularGroup.coe_T_zpow]
            simp
          · rw [sl2Int_mul_10, sl2Int_mul_10, sl2Int_mul_11, ModularGroup.coe_S,
              ModularGroup.coe_T_zpow]
            exact hc
          · rw [sl2Int_mul_11, sl2Int_mul_10, sl2Int_mul_11, ModularGroup.coe_S,
              ModularGroup.coe_T_zpow]
            simpa using hd_neg
        rw [hg_eq]
        exact K.mul_mem (K.mul_mem hS hS) (K.zpow_mem hT (-g 0 1))
    · let q := g 0 0 / g 1 0
      let g' := ModularGroup.S * (ModularGroup.T ^ (-q) * g)
      have hg'_10 : g' 1 0 = g 0 0 % g 1 0 := by
        have hdiv : g 1 0 * q + g 0 0 % g 1 0 = g 0 0 := Int.mul_ediv_add_emod (g 0 0) (g 1 0)
        dsimp only [g']
        rw [sl2Int_mul_10, sl2Int_mul_00, ModularGroup.coe_S, ModularGroup.coe_T_zpow]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
          add_zero]
        linear_combination -hdiv
      have hlt : (g' 1 0).natAbs < n := by
        rw [← hn, hg'_10]
        have hpos := Int.emod_nonneg (g 0 0) hc
        have hmod_lt := Int.emod_lt (g 0 0) hc
        omega
      have hg'_mem : g' ∈ K := ih (g' 1 0).natAbs hlt g' rfl
      have hg_rec : g = ModularGroup.T ^ q * (ModularGroup.S⁻¹ * g') := by
        dsimp only [g']
        group
      rw [hg_rec]
      exact K.mul_mem (K.zpow_mem hT q) (K.mul_mem (K.inv_mem hS) hg'_mem)

theorem trivial_cocycle_pow {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M]
    [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (htriv : ∀ (g : G) (m : M), g • m = m) (c : OneCocycle R G M) (g : G) :
    ∀ n : ℕ, c (g ^ n) = n • c g
  | 0 => by rw [pow_zero, c.map_one, zero_smul]
  | n + 1 => by
    rw [pow_succ', c.map_mul_cocycle, htriv, trivial_cocycle_pow htriv c g n, succ_nsmul']

/-- Every `1`-cocycle on `SL(2, ℤ)` into a trivial `SL(2, ℤ)`-module is annihilated by `12`. -/
theorem twelve_smul_sl2_cocycle_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [DistribMulAction SL(2, ℤ) M] [SMulCommClass SL(2, ℤ) R M]
    (htriv : ∀ (g : SL(2, ℤ)) (m : M), g • m = m) (c : OneCocycle R SL(2, ℤ) M) :
    (12 : ℕ) • c = 0 := by
  let d := (12 : ℕ) • c
  have hS4 : ModularGroup.S ^ 4 = 1 := by decide
  have hST6 : (ModularGroup.S * ModularGroup.T) ^ 6 = 1 := by decide
  have hcS4 : (4 : ℕ) • c ModularGroup.S = 0 := by
    rw [← trivial_cocycle_pow htriv c ModularGroup.S 4, hS4, c.map_one]
  have hcST6 : (6 : ℕ) • (c ModularGroup.S + c ModularGroup.T) = 0 := by
    have hmul : c (ModularGroup.S * ModularGroup.T) = c ModularGroup.S + c ModularGroup.T := by
      rw [c.map_mul_cocycle, htriv]
    rw [← hmul, ← trivial_cocycle_pow htriv c _ 6, hST6, c.map_one]
  have hdS : (12 : ℕ) • c ModularGroup.S = 0 := by
    have h12 : (12 : ℕ) • c ModularGroup.S = (3 : ℕ) • ((4 : ℕ) • c ModularGroup.S) := by
      rw [← mul_nsmul]
    rw [h12, hcS4, smul_zero]
  have hdT : (12 : ℕ) • c ModularGroup.T = 0 := by
    have h2 : (12 : ℕ) • (c ModularGroup.S + c ModularGroup.T) = 0 := by
      have h12 :
          (12 : ℕ) • (c ModularGroup.S + c ModularGroup.T) =
            (2 : ℕ) • ((6 : ℕ) • (c ModularGroup.S + c ModularGroup.T)) := by
        rw [← mul_nsmul]
      rw [h12, hcST6, smul_zero]
    rw [nsmul_add, hdS, zero_add] at h2
    exact h2
  have hle : Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) ≤
      d.kerSubgroup := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact hdS
    · exact hdT
  rw [closure_modularS_modularT_eq_top] at hle
  exact OneCocycle.ext fun g => hle (Subgroup.mem_top g)

/-- On any `12`-torsion-free trivial `SL(2, ℤ)`-module `M`, every `1`-cocycle vanishes. -/
theorem sl2_cocycle_eq_zero_of_twelve_regular {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [DistribMulAction SL(2, ℤ) M] [SMulCommClass SL(2, ℤ) R M]
    (htriv : ∀ (g : SL(2, ℤ)) (m : M), g • m = m)
    (h12 : ∀ m : M, (12 : ℕ) • m = 0 → m = 0) (c : OneCocycle R SL(2, ℤ) M) :
    c = 0 :=
  OneCocycle.ext fun g =>
    h12 (c g) (congrArg (fun d : OneCocycle R SL(2, ℤ) M => d g)
      (twelve_smul_sl2_cocycle_eq_zero htriv c))

private theorem chi2_sl2_ident (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ZMod 2)
    (h₁ : a₁ * d₁ - b₁ * c₁ = 1) (h₂ : a₂ * d₂ - b₂ * c₂ = 1) :
    let a := a₁ * a₂ + b₁ * c₂
    let b := a₁ * b₂ + b₁ * d₂
    let c := c₁ * a₂ + d₁ * c₂
    let d := c₁ * b₂ + d₁ * d₂
    a * c + b * c + b * d = (a₁ * c₁ + b₁ * c₁ + b₁ * d₁) + (a₂ * c₂ + b₂ * c₂ + b₂ * d₂) := by
  revert a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
  decide

/-- Explicit mod-`2` abelianization `1`-cocycle `SL(2, ℤ) → 𝔽₂` (`S ↦ 1`, `T ↦ 1`), witnessing
sharpness of `IsUnit (12 : R)` at `p = 2`. -/
def sl2ModTwoCocycle : OneCocycle (ZMod 2) SL(2, ℤ) (TrivialActionModule (ZMod 2)) where
  toFun g :=
    let a : ZMod 2 := g 0 0
    let b : ZMod 2 := g 0 1
    let c : ZMod 2 := g 1 0
    let d : ZMod 2 := g 1 1
    ⟨a * c + b * c + b * d⟩
  map_mul_cocycle' g h := by
    apply TrivialActionModule.ext
    have hg_det :
        (g 0 0 : ZMod 2) * (g 1 1 : ZMod 2) - (g 0 1 : ZMod 2) * (g 1 0 : ZMod 2) = 1 := by
      simpa using congrArg (Int.cast (R := ZMod 2)) (sl2Int_det g)
    have hh_det :
        (h 0 0 : ZMod 2) * (h 1 1 : ZMod 2) - (h 0 1 : ZMod 2) * (h 1 0 : ZMod 2) = 1 := by
      simpa using congrArg (Int.cast (R := ZMod 2)) (sl2Int_det h)
    change (((g * h) 0 0 : ℤ) : ZMod 2) * (((g * h) 1 0 : ℤ) : ZMod 2) +
        (((g * h) 0 1 : ℤ) : ZMod 2) * (((g * h) 1 0 : ℤ) : ZMod 2) +
        (((g * h) 0 1 : ℤ) : ZMod 2) * (((g * h) 1 1 : ℤ) : ZMod 2) = _
    rw [sl2Int_mul_00, sl2Int_mul_01, sl2Int_mul_10, sl2Int_mul_11]
    simp only [Int.cast_add, Int.cast_mul]
    exact chi2_sl2_ident _ _ _ _ _ _ _ _ hg_det hh_det

@[simp]
theorem sl2ModTwoCocycle_apply_T : (sl2ModTwoCocycle ModularGroup.T).val = 1 := by
  change ((ModularGroup.T 0 0 : ZMod 2) * (ModularGroup.T 1 0 : ZMod 2) +
    (ModularGroup.T 0 1 : ZMod 2) * (ModularGroup.T 1 0 : ZMod 2) +
    (ModularGroup.T 0 1 : ZMod 2) * (ModularGroup.T 1 1 : ZMod 2)) = 1
  rw [ModularGroup.coe_T]
  decide

private theorem zmod3_cases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1 := by decide

private def chi3Val (a b c d : ZMod 3) : ZMod 3 :=
  a * c + b * d * (1 - c ^ 2) + c * d

private theorem chi3_sl2_ident (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ZMod 3)
    (h₁ : a₁ * d₁ - b₁ * c₁ = 1) (h₂ : a₂ * d₂ - b₂ * c₂ = 1) :
    chi3Val (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂) (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
      chi3Val a₁ b₁ c₁ d₁ + chi3Val a₂ b₂ c₂ d₂ := by
  rcases zmod3_cases c₁ with rfl | rfl | rfl
  · rcases zmod3_cases a₁ with rfl | rfl | rfl
    · exfalso
      revert b₁ d₁ h₁
      decide
    · have hd₁ : d₁ = 1 := by linear_combination h₁
      subst hd₁
      rcases zmod3_cases c₂ with rfl | rfl | rfl
      · revert b₁ a₂ b₂ d₂ h₂
        decide
      · have hb₂ : b₂ = a₂ * d₂ - 1 := by linear_combination -h₂
        subst hb₂
        revert b₁ a₂ d₂
        decide
      · have hb₂ : b₂ = 1 - a₂ * d₂ := by linear_combination h₂
        subst hb₂
        revert b₁ a₂ d₂
        decide
    · have hd₁ : d₁ = -1 := by linear_combination -h₁
      subst hd₁
      rcases zmod3_cases c₂ with rfl | rfl | rfl
      · revert b₁ a₂ b₂ d₂ h₂
        decide
      · have hb₂ : b₂ = a₂ * d₂ - 1 := by linear_combination -h₂
        subst hb₂
        revert b₁ a₂ d₂
        decide
      · have hb₂ : b₂ = 1 - a₂ * d₂ := by linear_combination h₂
        subst hb₂
        revert b₁ a₂ d₂
        decide
  · have hb₁ : b₁ = a₁ * d₁ - 1 := by linear_combination -h₁
    subst hb₁
    rcases zmod3_cases c₂ with rfl | rfl | rfl
    · rcases zmod3_cases a₂ with rfl | rfl | rfl
      · exfalso
        revert b₂ d₂ h₂
        decide
      · have hd₂ : d₂ = 1 := by linear_combination h₂
        subst hd₂
        revert a₁ d₁ b₂
        decide
      · have hd₂ : d₂ = -1 := by linear_combination -h₂
        subst hd₂
        revert a₁ d₁ b₂
        decide
    · have hb₂ : b₂ = a₂ * d₂ - 1 := by linear_combination -h₂
      subst hb₂
      revert a₁ d₁ a₂ d₂
      decide
    · have hb₂ : b₂ = 1 - a₂ * d₂ := by linear_combination h₂
      subst hb₂
      revert a₁ d₁ a₂ d₂
      decide
  · have hb₁ : b₁ = 1 - a₁ * d₁ := by linear_combination h₁
    subst hb₁
    rcases zmod3_cases c₂ with rfl | rfl | rfl
    · rcases zmod3_cases a₂ with rfl | rfl | rfl
      · exfalso
        revert b₂ d₂ h₂
        decide
      · have hd₂ : d₂ = 1 := by linear_combination h₂
        subst hd₂
        revert a₁ d₁ b₂
        decide
      · have hd₂ : d₂ = -1 := by linear_combination -h₂
        subst hd₂
        revert a₁ d₁ b₂
        decide
    · have hb₂ : b₂ = a₂ * d₂ - 1 := by linear_combination -h₂
      subst hb₂
      revert a₁ d₁ a₂ d₂
      decide
    · have hb₂ : b₂ = 1 - a₂ * d₂ := by linear_combination h₂
      subst hb₂
      revert a₁ d₁ a₂ d₂
      decide

/-- Explicit mod-`3` abelianization `1`-cocycle `SL(2, ℤ) → 𝔽₃` (`S ↦ 0`, `T ↦ 1`), witnessing
sharpness of `IsUnit (12 : R)` at `p = 3`. -/
def sl2ModThreeCocycle : OneCocycle (ZMod 3) SL(2, ℤ) (TrivialActionModule (ZMod 3)) where
  toFun g :=
    let a : ZMod 3 := g 0 0
    let b : ZMod 3 := g 0 1
    let c : ZMod 3 := g 1 0
    let d : ZMod 3 := g 1 1
    ⟨a * c + b * d * (1 - c ^ 2) + c * d⟩
  map_mul_cocycle' g h := by
    apply TrivialActionModule.ext
    have hg_det :
        (g 0 0 : ZMod 3) * (g 1 1 : ZMod 3) - (g 0 1 : ZMod 3) * (g 1 0 : ZMod 3) = 1 := by
      simpa using congrArg (Int.cast (R := ZMod 3)) (sl2Int_det g)
    have hh_det :
        (h 0 0 : ZMod 3) * (h 1 1 : ZMod 3) - (h 0 1 : ZMod 3) * (h 1 0 : ZMod 3) = 1 := by
      simpa using congrArg (Int.cast (R := ZMod 3)) (sl2Int_det h)
    change chi3Val (((g * h) 0 0 : ℤ) : ZMod 3) (((g * h) 0 1 : ℤ) : ZMod 3)
        (((g * h) 1 0 : ℤ) : ZMod 3) (((g * h) 1 1 : ℤ) : ZMod 3) =
      chi3Val (g 0 0) (g 0 1) (g 1 0) (g 1 1) + chi3Val (h 0 0) (h 0 1) (h 1 0) (h 1 1)
    rw [sl2Int_mul_00, sl2Int_mul_01, sl2Int_mul_10, sl2Int_mul_11]
    simp only [Int.cast_add, Int.cast_mul]
    exact chi3_sl2_ident _ _ _ _ _ _ _ _ hg_det hh_det

@[simp]
theorem sl2ModThreeCocycle_apply_T : (sl2ModThreeCocycle ModularGroup.T).val = 1 := by
  change ((ModularGroup.T 0 0 : ZMod 3) * (ModularGroup.T 1 0 : ZMod 3) +
    (ModularGroup.T 0 1 : ZMod 3) * (ModularGroup.T 1 1 : ZMod 3) *
      (1 - (ModularGroup.T 1 0 : ZMod 3) ^ 2) +
    (ModularGroup.T 1 0 : ZMod 3) * (ModularGroup.T 1 1 : ZMod 3)) = 1
  rw [ModularGroup.coe_T]
  decide

/-- Non-vanishing of `sl2ModTwoCocycle` on `SL(2, ℤ)` and on `Γ₁(3)` (sharpness at `p = 2`). -/
theorem mkH1_sl2ModTwoCocycle_ne_zero :
    mkH1 sl2ModTwoCocycle ≠ 0 ∧
      resH1 (CongruenceSubgroup.Gamma1 3).subtype (mkH1 sl2ModTwoCocycle) ≠ 0 := by
  have hres : resH1 (CongruenceSubgroup.Gamma1 3).subtype (mkH1 sl2ModTwoCocycle) ≠ 0 := by
    intro h0
    rw [resH1_mkH1, mkH1_eq_zero_iff,
      oneCoboundary_eq_bot_of_trivial TrivialActionModule.trivial_smul, Submodule.mem_bot] at h0
    let t₃ : CongruenceSubgroup.Gamma1 3 := ⟨ModularGroup.T, by
      rw [CongruenceSubgroup.Gamma1_mem, ModularGroup.coe_T]
      exact ⟨by decide, by decide, by decide⟩⟩
    have hval := congrArg (fun d => (d t₃).val) h0
    change (sl2ModTwoCocycle ModularGroup.T).val = 0 at hval
    rw [sl2ModTwoCocycle_apply_T] at hval
    exact one_ne_zero hval
  refine ⟨fun h0 => hres ?_, hres⟩
  rw [h0, map_zero]

/-- Non-vanishing of `sl2ModThreeCocycle` on `SL(2, ℤ)` and on `Γ₁(5)` (sharpness at `p = 3`). -/
theorem mkH1_sl2ModThreeCocycle_ne_zero :
    mkH1 sl2ModThreeCocycle ≠ 0 ∧
      resH1 (CongruenceSubgroup.Gamma1 5).subtype (mkH1 sl2ModThreeCocycle) ≠ 0 := by
  have hres : resH1 (CongruenceSubgroup.Gamma1 5).subtype (mkH1 sl2ModThreeCocycle) ≠ 0 := by
    intro h0
    rw [resH1_mkH1, mkH1_eq_zero_iff,
      oneCoboundary_eq_bot_of_trivial TrivialActionModule.trivial_smul, Submodule.mem_bot] at h0
    let t₅ : CongruenceSubgroup.Gamma1 5 := ⟨ModularGroup.T, by
      rw [CongruenceSubgroup.Gamma1_mem, ModularGroup.coe_T]
      exact ⟨by decide, by decide, by decide⟩⟩
    have hval := congrArg (fun d => (d t₅).val) h0
    change (sl2ModThreeCocycle ModularGroup.T).val = 0 at hval
    rw [sl2ModThreeCocycle_apply_T] at hval
    exact one_ne_zero hval
  refine ⟨fun h0 => hres ?_, hres⟩
  rw [h0, map_zero]

end SL2ZGenerationAndSharpness

end ModularityLifting.IharaCongruence.ArithmeticDegeneracy
