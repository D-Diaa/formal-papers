module

public import PaperLib.GroupTheory.GroupCohomology.BaerSum
public import PaperLib.GroupTheory.GroupExtension.Basic
public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import TauCeti.GroupTheory.GroupExtension.ZModFour
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import TauCeti.Topology.Algebra.GroupExtension.Cohomology

import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Generalized Finite Heisenberg Extensions

This module develops generalized finite Heisenberg central extensions on top of `Mathlib`,
`TauCeti`, and `PaperLib`: alternating bimultiplicative cocycles, the cup-product subgroup
$\Lambda_{\mathrm{cup}}^2(H, N) \le H^2(H, N)$, $\mathbb{F}_p^\times$-weight actions, the
four-way characterization `isHeisenberg_tfae` for odd primes $p \neq 2$, closure under Baer sums,
pullbacks, and pushouts, the odd-prime witness on `TauCeti.HeisenbergGroup (ZMod p)`, and the
$p = 2$ sharpness counterexample on `TauCeti.zmodFourExtension`.

The $p$-adic and profinite theory (antisymmetrization over $\mathbb{Z}_p$, unconditional structure
of profinite central extensions of finite-rank free $\mathbb{Z}_p$-modules, and existence and
uniqueness of mod-$p$ Heisenberg reductions) lives in
`PaperLib.GroupTheory.PGroup.PadicHeisenbergExtension`.

## Main declarations

- `GroupExtension.IsAlternatingBilinearMap`, `GroupExtension.IsAlternatingBilinearCocycle`,
  `GroupExtension.bimultiplicativeWeightHom`, `groupCohomology.cupTensorFactorSet`,
  `groupCohomology.cupTensorSubgroup`, `GroupExtension.HasCupProductClass`,
  `GroupExtension.HasFpUnitsWeightAction`.
- `GroupExtension.isHeisenberg_tfae`, `GroupExtension.isAlternatingBilinearCocycle_baerSum`,
  `GroupExtension.isAlternatingBilinearCocycle_pullback`,
  `GroupExtension.isAlternatingBilinearCocycle_pushout`.
- `GroupExtension.heisenbergCentralExtension`,
  `GroupExtension.isEmpty_splitting_heisenbergCentralExtension`,
  `GroupExtension.heisenbergGroup_zmod_pow_eq_one`,
  `GroupExtension.isAlternatingBilinearCocycle_heisenbergCentralExtension`,
  `GroupExtension.hasFpUnitsWeightAction_zmodFourExtension`,
  `GroupExtension.hasCupProductClass_zmodFourExtension`,
  `GroupExtension.not_forall_sq_eq_one_zmodFour`,
  `GroupExtension.not_isAlternatingBilinearCocycle_zmodFourExtension`.
-/

@[expose] public section

open Multiplicative

namespace GroupExtension

section AlternatingBimultiplicative

variable {N E H : Type*} [CommGroup N] [Group E] [CommGroup H]

/-- A bimultiplicative homomorphism $B : H \to* H \to* N$ is *alternating* if $B(h, h) = 1$. -/
def IsAlternatingBilinearMap (B : H →* H →* N) : Prop := ∀ h : H, B h h = 1

lemma isAlternatingBilinearMap_def (B : H →* H →* N) :
    IsAlternatingBilinearMap B = (∀ h : H, B h h = 1) := rfl

@[simp, grind =]
lemma isAlternatingBilinearMap_iff {B : H →* H →* N} :
    IsAlternatingBilinearMap B ↔ ∀ h : H, B h h = 1 := Iff.rfl

/-- Skew-symmetry $B(h_2, h_1) = B(h_1, h_2)^{-1}$ of an alternating bimultiplicative map. -/
theorem IsAlternatingBilinearMap.map_swap {B : H →* H →* N} (hB : IsAlternatingBilinearMap B)
    (h₁ h₂ : H) : B h₂ h₁ = (B h₁ h₂)⁻¹ := by
  have h12 := hB (h₁ * h₂)
  simp only [map_mul, MonoidHom.mul_apply, hB h₁, hB h₂, one_mul, mul_one] at h12
  exact eq_inv_of_mul_eq_one_right (mul_comm (B h₁ h₂) (B h₂ h₁) ▸ h12)

/-- Pointwise trivial bimultiplicative map is alternating. -/
theorem isAlternatingBilinearMap_one : IsAlternatingBilinearMap (1 : H →* H →* N) := fun _ ↦ rfl

/-- Pointwise product of alternating bimultiplicative maps is alternating. -/
theorem IsAlternatingBilinearMap.mul {B₁ B₂ : H →* H →* N}
    (h₁ : IsAlternatingBilinearMap B₁) (h₂ : IsAlternatingBilinearMap B₂) :
    IsAlternatingBilinearMap (B₁ * B₂) := fun h ↦ by simp [h₁ h, h₂ h]

/-- Pointwise inverse of an alternating bimultiplicative map is alternating. -/
theorem IsAlternatingBilinearMap.inv {B : H →* H →* N} (hB : IsAlternatingBilinearMap B) :
    IsAlternatingBilinearMap B⁻¹ := fun h ↦ by simp [hB h]

/-- Precomposing a bimultiplicative map in both arguments with $f : H' \to* H$. -/
def pullbackBilinearMap {H' : Type*} [CommGroup H'] (B : H →* H →* N) (f : H' →* H) :
    H' →* H' →* N :=
  { toFun x := (B (f x)).comp f, map_one' := by ext y; simp, map_mul' _ _ := by ext y; simp }

@[simp, grind =]
lemma pullbackBilinearMap_apply {H' : Type*} [CommGroup H'] (B : H →* H →* N) (f : H' →* H)
    (x y : H') : pullbackBilinearMap B f x y = B (f x) (f y) := rfl

/-- Pulling back an alternating bimultiplicative map preserves the alternating condition. -/
theorem IsAlternatingBilinearMap.pullback {H' : Type*} [CommGroup H'] {B : H →* H →* N}
    (hB : IsAlternatingBilinearMap B) (f : H' →* H) :
    IsAlternatingBilinearMap (pullbackBilinearMap B f) := fun x ↦ hB (f x)

/-- Postcomposing a bimultiplicative map with $g : N \to* N'$. -/
def pushoutBilinearMap {N' : Type*} [CommGroup N'] (B : H →* H →* N) (g : N →* N') :
    H →* H →* N' := (MonoidHom.compHom g).comp B

@[simp, grind =]
lemma pushoutBilinearMap_apply {N' : Type*} [CommGroup N'] (B : H →* H →* N) (g : N →* N')
    (x y : H) : pushoutBilinearMap B g x y = g (B x y) := rfl

/-- Pushing out an alternating bimultiplicative map preserves the alternating condition. -/
theorem IsAlternatingBilinearMap.pushout {N' : Type*} [CommGroup N'] {B : H →* H →* N}
    (hB : IsAlternatingBilinearMap B) (g : N →* N') :
    IsAlternatingBilinearMap (pushoutBilinearMap B g) := fun x ↦ by simp [hB x]

section TrivialAction

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- A group extension $S : 1 \to N \to E \to H \to 1$ of commutative groups $N$ and $H$ is
*represented by an alternating bilinear cocycle* if it is equivalent to the factor-set extension of
an alternating bimultiplicative map $B : H \to* H \to* N$ for the trivial action of $H$ on $N$. -/
def IsAlternatingBilinearCocycle (S : GroupExtension N E H) : Prop :=
  ∃ B : H →* H →* N, IsAlternatingBilinearMap B ∧
    Nonempty ((TauCeti.FactorSet.ofBimultiplicative B
      TauCeti.trivialMulDistribMulAction_smul).groupExtension.Equiv S)

lemma isAlternatingBilinearCocycle_def (S : GroupExtension N E H) :
    S.IsAlternatingBilinearCocycle = (∃ B : H →* H →* N, IsAlternatingBilinearMap B ∧
      Nonempty ((TauCeti.FactorSet.ofBimultiplicative B
        TauCeti.trivialMulDistribMulAction_smul).groupExtension.Equiv S)) := rfl

@[grind =]
lemma isAlternatingBilinearCocycle_iff (S : GroupExtension N E H) :
    S.IsAlternatingBilinearCocycle ↔ ∃ B : H →* H →* N, IsAlternatingBilinearMap B ∧
      Nonempty ((TauCeti.FactorSet.ofBimultiplicative B
        TauCeti.trivialMulDistribMulAction_smul).groupExtension.Equiv S) := Iff.rfl

/-- Any extension represented by an alternating bilinear cocycle is central. -/
theorem IsAlternatingBilinearCocycle.isCentral {S : GroupExtension N E H}
    (hS : S.IsAlternatingBilinearCocycle) : S.IsCentral := by
  rcases hS with ⟨B, _, ⟨e⟩⟩
  let β := TauCeti.FactorSet.ofBimultiplicative B TauCeti.trivialMulDistribMulAction_smul
  exact ((isCentral_iff β.groupExtension).mpr (TauCeti.FactorSet.groupExtension_inl β ▸
    TauCeti.FactorSet.inl_range_le_center β TauCeti.trivialMulDistribMulAction_smul)).of_equiv e

/-- Invariance of `IsAlternatingBilinearCocycle` across `GroupExtension.Equiv`. -/
theorem Equiv.isAlternatingBilinearCocycle_iff {E' : Type*} [Group E']
    {S : GroupExtension N E H} {S' : GroupExtension N E' H} (e : S.Equiv S') :
    S.IsAlternatingBilinearCocycle ↔ S'.IsAlternatingBilinearCocycle :=
  ⟨fun ⟨B, hB, ⟨e₀⟩⟩ ↦ ⟨B, hB, ⟨e₀.trans e⟩⟩, fun ⟨B, hB, ⟨e₀⟩⟩ ↦ ⟨B, hB, ⟨e₀.trans e.symm⟩⟩⟩

/-- In the twisted product of an alternating bimultiplicative map $B$, $(n, h)^k = (n^k, h^k)$. -/
theorem alternating_factorSet_pow (B : H →* H →* N) (hB : IsAlternatingBilinearMap B)
    (x : (TauCeti.FactorSet.ofBimultiplicative B
      TauCeti.trivialMulDistribMulAction_smul).Extension) (k : ℕ) :
    x ^ k = ⟨x.left ^ k, x.right ^ k⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]; ext <;> simp [TauCeti.trivialMulDistribMulAction_smul, hB x.right, pow_succ]

/-- If $N$ and $H$ have exponent dividing $m$, then any extension represented by an alternating
bilinear cocycle has exponent dividing $m$. -/
theorem IsAlternatingBilinearCocycle.pow_eq_one {S : GroupExtension N E H}
    (hS : S.IsAlternatingBilinearCocycle) {m : ℕ} (hN : ∀ n : N, n ^ m = 1)
    (hH : ∀ h : H, h ^ m = 1) (x : E) : x ^ m = 1 := by
  rcases hS with ⟨B, hB, ⟨e⟩⟩
  rw [← e.apply_symm_apply x, ← map_pow, alternating_factorSet_pow B hB]
  rw [show (⟨(e.symm x).left ^ m, (e.symm x).right ^ m⟩ : (TauCeti.FactorSet.ofBimultiplicative B
    TauCeti.trivialMulDistribMulAction_smul).Extension) = 1 from by ext <;> simp [hN, hH], map_one]

/-- Equivariant group action on the twisted product of a bimultiplicative map $B$ induced by
compatible actions `fN : G →* MulAut N` and `fH : G →* MulAut H` satisfying
$B(g \cdot x, g \cdot y) = g \cdot B(x, y)$. -/
def bimultiplicativeWeightHom {G : Type*} [Group G] (B : H →* H →* N)
    (fN : G →* MulAut N) (fH : G →* MulAut H)
    (hB : ∀ (g : G) (x y : H), B (fH g x) (fH g y) = fN g (B x y)) :
    G →* MulAut (TauCeti.FactorSet.ofBimultiplicative B
      TauCeti.trivialMulDistribMulAction_smul).Extension where
  toFun g :=
    { toFun x := ⟨fN g x.left, fH g x.right⟩, invFun x := ⟨fN g⁻¹ x.left, fH g⁻¹ x.right⟩
      left_inv x := by ext <;> simp [map_inv]
      right_inv x := by ext <;> simp [map_inv]
      map_mul' x y := by ext <;> simp [TauCeti.trivialMulDistribMulAction_smul, hB g] }
  map_one' := MulEquiv.ext fun x ↦ by ext <;> simp
  map_mul' g₁ g₂ := MulEquiv.ext fun x ↦ by ext <;> simp

@[simp, grind =]
lemma bimultiplicativeWeightHom_apply_left {G : Type*} [Group G] (B : H →* H →* N)
    (fN : G →* MulAut N) (fH : G →* MulAut H)
    (hB : ∀ (g : G) (x y : H), B (fH g x) (fH g y) = fN g (B x y)) (g : G)
    (x : (TauCeti.FactorSet.ofBimultiplicative B
      TauCeti.trivialMulDistribMulAction_smul).Extension) :
    (bimultiplicativeWeightHom B fN fH hB g x).left = fN g x.left := rfl

@[simp, grind =]
lemma bimultiplicativeWeightHom_apply_right {G : Type*} [Group G] (B : H →* H →* N)
    (fN : G →* MulAut N) (fH : G →* MulAut H)
    (hB : ∀ (g : G) (x y : H), B (fH g x) (fH g y) = fN g (B x y)) (g : G)
    (x : (TauCeti.FactorSet.ofBimultiplicative B
      TauCeti.trivialMulDistribMulAction_smul).Extension) :
    (bimultiplicativeWeightHom B fN fH hB g x).right = fH g x.right := rfl

end TrivialAction

end AlternatingBimultiplicative

end GroupExtension

namespace groupCohomology

section CupTensor

variable {p : ℕ} {H N : Type*} [CommGroup H] [CommGroup N]

/-- Raising a $p$-torsion element $n \in N$ to `ZMod.cast c : ℤ` defines a multiplicative
homomorphism `Multiplicative (ZMod p) →* N`. -/
def zmodPowHom (n : N) (hn : n ^ p = 1) : Multiplicative (ZMod p) →* N where
  toFun c := n ^ (ZMod.cast (toAdd c) : ℤ)
  map_one' := by simp
  map_mul' c₁ c₂ := by
    rw [toAdd_mul, ← zpow_add]
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd ((ZMod.cast (toAdd c₁ + toAdd c₂) : ℤ) -
      ((ZMod.cast (toAdd c₁) : ℤ) + (ZMod.cast (toAdd c₂) : ℤ))) p).mp (by push_cast; simp)
      with ⟨k, hk⟩
    rw [eq_add_of_sub_eq' hk, zpow_add, zpow_mul, zpow_natCast, hn, one_zpow, mul_one]

@[simp, grind =]
lemma zmodPowHom_apply (n : N) (hn : n ^ p = 1) (c : Multiplicative (ZMod p)) :
    zmodPowHom n hn c = n ^ (ZMod.cast (toAdd c) : ℤ) := rfl

lemma zmodPowHom_ofAdd_add (n : N) (hn : n ^ p = 1) (a b : ZMod p) :
    zmodPowHom n hn (ofAdd (a + b)) = zmodPowHom n hn (ofAdd a) * zmodPowHom n hn (ofAdd b) := by
  rw [ofAdd_add, map_mul]

lemma zmodPowHom_ofAdd_sub (n : N) (hn : n ^ p = 1) (a b : ZMod p) :
    zmodPowHom n hn (ofAdd (a - b)) = zmodPowHom n hn (ofAdd a) / zmodPowHom n hn (ofAdd b) := by
  rw [ofAdd_sub, map_div]

lemma zmodPowHom_ofAdd_eq_pow_val [NeZero p] (n : N) (hn : n ^ p = 1) (c : ZMod p) :
    zmodPowHom n hn (ofAdd c) = n ^ c.val := by
  rw [zmodPowHom_apply, toAdd_ofAdd, ZMod.cast_eq_val, zpow_natCast]

/-- Lifting an additive bi-homomorphism $c : H \to H \to \mathbb{Z}/p\mathbb{Z}$ along `zmodPowHom`
to a bimultiplicative homomorphism $H \to* H \to* N$. -/
def zmodCochainBilinear (c : H → H → ZMod p) (hc1L : ∀ y, c 1 y = 0) (hc1R : ∀ x, c x 1 = 0)
    (hcmulL : ∀ x₁ x₂ y, c (x₁ * x₂) y = c x₁ y + c x₂ y)
    (hcmulR : ∀ x y₁ y₂, c x (y₁ * y₂) = c x y₁ + c x y₂)
    (n : N) (hn : n ^ p = 1) : H →* H →* N where
  toFun h₁ :=
    { toFun h₂ := zmodPowHom n hn (ofAdd (c h₁ h₂))
      map_one' := by rw [hc1R, ofAdd_zero, map_one]
      map_mul' h₂ h₃ := by rw [hcmulR, zmodPowHom_ofAdd_add] }
  map_one' := MonoidHom.ext fun h₂ ↦ by
    change zmodPowHom n hn (ofAdd (c 1 h₂)) = 1; rw [hc1L, ofAdd_zero, map_one]
  map_mul' h₁ h₂ := MonoidHom.ext fun h₃ ↦ by
    change zmodPowHom n hn (ofAdd (c (h₁ * h₂) h₃)) =
      zmodPowHom n hn (ofAdd (c h₁ h₃)) * zmodPowHom n hn (ofAdd (c h₂ h₃))
    rw [hcmulL, zmodPowHom_ofAdd_add]

/-- Bimultiplicative pairing $(h_1, h_2) \mapsto n^{(\chi \smile \psi)(h_1, h_2)}$ attached to
characters $\chi, \psi : H \to* \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ and $n^p = 1$. -/
def cupTensorBilinear (χ ψ : H →* Multiplicative (ZMod p)) (n : N) (hn : n ^ p = 1) :
    H →* H →* N :=
  zmodCochainBilinear (cupCocycle χ ψ) (cupCocycle_one_left χ ψ) (cupCocycle_one_right χ ψ)
    (cupCocycle_mul_left χ ψ) (cupCocycle_mul_right χ ψ) n hn

@[simp, grind =]
lemma cupTensorBilinear_apply (χ ψ : H →* Multiplicative (ZMod p)) (n : N) (hn : n ^ p = 1)
    (h₁ h₂ : H) : cupTensorBilinear χ ψ n hn h₁ h₂ = zmodPowHom n hn (ofAdd (cupCocycle χ ψ h₁ h₂))
    := rfl

section TrivialAction

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- Elementary cup-product factor set $(\chi \smile \psi) \otimes n : H \times H \to N$. -/
def cupTensorFactorSet (χ ψ : H →* Multiplicative (ZMod p)) (n : N) (hn : n ^ p = 1) :
    TauCeti.FactorSet H N :=
  TauCeti.FactorSet.ofBimultiplicative (cupTensorBilinear χ ψ n hn)
    TauCeti.trivialMulDistribMulAction_smul

lemma cupTensorFactorSet_def (χ ψ : H →* Multiplicative (ZMod p)) (n : N) (hn : n ^ p = 1) :
    cupTensorFactorSet χ ψ n hn = TauCeti.FactorSet.ofBimultiplicative (cupTensorBilinear χ ψ n hn)
      TauCeti.trivialMulDistribMulAction_smul := rfl

@[simp, grind =]
lemma cupTensorFactorSet_apply (χ ψ : H →* Multiplicative (ZMod p)) (n : N) (hn : n ^ p = 1)
    (x : H × H) :
    cupTensorFactorSet χ ψ n hn x = zmodPowHom n hn (ofAdd (cupCocycle χ ψ x.1 x.2)) := by
  rw [cupTensorFactorSet_def, TauCeti.FactorSet.ofBimultiplicative_apply, cupTensorBilinear_apply]

/-- Antisymmetrized bimultiplicative pairing
$(h_1, h_2) \mapsto n^{2^{-1} \cdot \mathrm{antisymCup}(\chi \smile \psi)(h_1, h_2)}$. -/
def antisymCupTensorBilinear (χ ψ : H →* Multiplicative (ZMod p)) (n : N) (hn : n ^ p = 1) :
    H →* H →* N :=
  zmodCochainBilinear (fun h₁ h₂ ↦ (2 : ZMod p)⁻¹ * antisymCup (cupCocycle χ ψ) h₁ h₂)
    (fun y ↦ by
      rw [antisymCup_apply, cupCocycle_one_left, cupCocycle_one_right, sub_self, mul_zero])
    (fun x ↦ by
      rw [antisymCup_apply, cupCocycle_one_right, cupCocycle_one_left, sub_self, mul_zero])
    (fun x₁ x₂ y ↦ by simp only [antisymCup_apply, cupCocycle_mul_left, cupCocycle_mul_right]; ring)
    (fun x y₁ y₂ ↦ by simp only [antisymCup_apply, cupCocycle_mul_right, cupCocycle_mul_left]; ring)
    n hn

@[simp, grind =]
lemma antisymCupTensorBilinear_apply (χ ψ : H →* Multiplicative (ZMod p)) (n : N) (hn : n ^ p = 1)
    (h₁ h₂ : H) : antisymCupTensorBilinear χ ψ n hn h₁ h₂ =
      zmodPowHom n hn (ofAdd ((2 : ZMod p)⁻¹ * antisymCup (cupCocycle χ ψ) h₁ h₂)) := rfl

lemma isAlternating_antisymCupTensorBilinear (χ ψ : H →* Multiplicative (ZMod p)) (n : N)
    (hn : n ^ p = 1) :
    GroupExtension.IsAlternatingBilinearMap (antisymCupTensorBilinear χ ψ n hn) := fun h ↦ by
  rw [antisymCupTensorBilinear_apply, antisymCup_self, mul_zero, ofAdd_zero, map_one]

end TrivialAction

end CupTensor

section CupTensorSubgroup

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- The cup-product subgroup $\Lambda_{\mathrm{cup}}^2(H, N) \le H^2(H, N)$ generated by the
cohomology classes of all elementary cup-product factor sets $(\chi \smile \psi) \otimes n$. -/
noncomputable def cupTensorSubgroup (p : ℕ) (H N : Type) [CommGroup H] [CommGroup N] :
    AddSubgroup (H2 (Rep.ofMulDistribMulAction H N)) :=
  AddSubgroup.closure {c | ∃ (χ ψ : H →* Multiplicative (ZMod p)) (n : N) (hn : n ^ p = 1),
    (cupTensorFactorSet χ ψ n hn).cohomologyClass = c}

lemma cupTensorSubgroup_def (p : ℕ) (H N : Type) [CommGroup H] [CommGroup N] :
    cupTensorSubgroup p H N = AddSubgroup.closure
      {c | ∃ (χ ψ : H →* Multiplicative (ZMod p)) (n : N) (hn : n ^ p = 1),
        (cupTensorFactorSet χ ψ n hn).cohomologyClass = c} := rfl

lemma cohomologyClass_cupTensorFactorSet_mem {p : ℕ} {H N : Type} [CommGroup H] [CommGroup N]
    (χ ψ : H →* Multiplicative (ZMod p)) (n : N) (hn : n ^ p = 1) :
    (cupTensorFactorSet χ ψ n hn).cohomologyClass ∈ cupTensorSubgroup p H N :=
  AddSubgroup.subset_closure ⟨χ, ψ, n, hn, rfl⟩

/-- When $p \neq 2$ is prime, every elementary cup-product factor set $(\chi \smile \psi) \otimes n$
is cohomologous to the alternating bimultiplicative factor set of `antisymCupTensorBilinear`. -/
theorem cohomologyClass_cupTensorFactorSet_eq_antisym {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {H N : Type} [CommGroup H] [CommGroup N]
    (χ ψ : H →* Multiplicative (ZMod p)) (n : N) (hn : n ^ p = 1) :
    (cupTensorFactorSet χ ψ n hn).cohomologyClass =
      (TauCeti.FactorSet.ofBimultiplicative (antisymCupTensorBilinear χ ψ n hn)
        TauCeti.trivialMulDistribMulAction_smul).cohomologyClass := by
  have h2 : (2 : ZMod p) ≠ 0 := fun h0 ↦
    ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h0)).elim
      (Fact.out : p.Prime).ne_one hp
  have h2inv : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  rw [TauCeti.FactorSet.cohomologyClass_eq_iff]
  refine ⟨fun h ↦ zmodPowHom n hn (ofAdd (-(2 : ZMod p)⁻¹ * (toAdd (χ h) * toAdd (ψ h)))),
    fun h₁ h₂ ↦ ?_⟩
  simp only [TauCeti.trivialMulDistribMulAction_smul, cupTensorFactorSet_apply,
    TauCeti.FactorSet.ofBimultiplicative_apply, antisymCupTensorBilinear_apply]
  rw [← zmodPowHom_ofAdd_sub, ← zmodPowHom_ofAdd_add, ← zmodPowHom_ofAdd_sub]; congr 2
  simp only [antisymCup_apply, cupCocycle_apply, map_mul, toAdd_mul]
  linear_combination (toAdd (χ h₁) * toAdd (ψ h₂)) * h2inv

end CupTensorSubgroup

end groupCohomology

namespace GroupExtension

section OrderedProductHelper

/-- Sorting the product of two ordered products $\prod_i f_i(a_i)$ and $\prod_i f_i(b_i)$ collects
all central commutators $\omega(j, k, a_j, b_k)$ for $k < j$. -/
theorem orderedProd_mul_inl_gen {d : ℕ} {α N E : Type*} [Add α] [CommGroup N] [Group E]
    (inl : N →* E) (hinl_center : ∀ n : N, inl n ∈ Subgroup.center E)
    (f : Fin d → α → E) (hadd : ∀ i a b, f i a * f i b = f i (a + b))
    (ω : Fin d → Fin d → α → α → N)
    (hcomm : ∀ j k a b, k < j → f j a * f k b = inl (ω j k a b) * f k b * f j a)
    (a b : Fin d → α) :
    (List.ofFn fun i : Fin d ↦ f i (a i)).prod * (List.ofFn fun i : Fin d ↦ f i (b i)).prod =
      inl (Finset.univ.prod fun pq : Fin d × Fin d ↦
        if pq.2 < pq.1 then ω pq.1 pq.2 (a pq.1) (b pq.2) else 1) *
        (List.ofFn fun i : Fin d ↦ f i (a i + b i)).prod := by
  have pull_single : ∀ {m : ℕ} (g : Fin m → E) (y : E) (w : Fin m → N),
      (∀ j : Fin m, g j * y = inl (w j) * y * g j) →
      (List.ofFn g).prod * y = inl (Finset.univ.prod w) * y * (List.ofFn g).prod := by
    intro m; induction m with
    | zero => intro _ _ _ _; simp
    | succ k ih =>
      intro g y w hw; simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, map_mul]
      have hstep := ih (fun j ↦ g j.succ) y (fun j ↦ w j.succ) (fun j ↦ hw j.succ)
      set c := inl (Finset.univ.prod fun j : Fin k ↦ w j.succ)
      have hc : ∀ z : E, z * c = c * z := Subgroup.mem_center_iff.mp (hinl_center _)
      calc (g 0 * (List.ofFn fun j : Fin k ↦ g j.succ).prod) * y
          = (g 0 * c) * y * (List.ofFn fun j : Fin k ↦ g j.succ).prod := by
              rw [mul_assoc, hstep]; group
        _ = c * (g 0 * y) * (List.ofFn fun j : Fin k ↦ g j.succ).prod := by
              rw [hc (g 0)]; group
        _ = (c * inl (w 0)) * y * (g 0 * (List.ofFn fun j : Fin k ↦ g j.succ).prod) := by
              rw [hw 0]; group
        _ = (inl (w 0) * c) * y * (g 0 * (List.ofFn fun j : Fin k ↦ g j.succ).prod) := by
              rw [← hc (inl (w 0))]
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    have hpull := pull_single (fun j : Fin d ↦ f j.succ (a j.succ)) (f 0 (b 0))
      (fun j ↦ ω j.succ 0 (a j.succ) (b 0))
      (fun j ↦ hcomm j.succ 0 (a j.succ) (b 0) (Fin.succ_pos j))
    have hih := ih (fun j ↦ f j.succ) (fun j ↦ hadd j.succ) (fun j k ↦ ω j.succ k.succ)
      (fun j k u v hlt ↦ hcomm j.succ k.succ u v (Fin.succ_lt_succ_iff.mpr hlt))
      (fun j ↦ a j.succ) (fun j ↦ b j.succ)
    set n_pull : N := Finset.univ.prod fun j : Fin d ↦ ω j.succ 0 (a j.succ) (b 0)
    set n_ih : N := Finset.univ.prod fun pq : Fin d × Fin d ↦
      if pq.2 < pq.1 then ω pq.1.succ pq.2.succ (a pq.1.succ) (b pq.2.succ) else 1
    have hsplit : (Finset.univ.prod fun pq : Fin (d + 1) × Fin (d + 1) ↦
        if pq.2 < pq.1 then ω pq.1 pq.2 (a pq.1) (b pq.2) else 1) = n_pull * n_ih := by
      rw [Fintype.prod_prod_type, Fin.prod_univ_succ, Finset.prod_eq_one (fun y _ ↦ by simp :
        ∀ y ∈ Finset.univ, (if y < (0 : Fin (d + 1)) then ω 0 y (a 0) (b y) else 1) = 1), one_mul]
      simp_rw [Fin.prod_univ_succ]; rw [Finset.prod_mul_distrib]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Fin.succ_pos j) h) ?_
      change _ = Finset.univ.prod fun pq : Fin d × Fin d ↦
        if pq.2 < pq.1 then ω pq.1.succ pq.2.succ (a pq.1.succ) (b pq.2.succ) else 1
      rw [Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
        simp [Fin.succ_lt_succ_iff]
    set P := (List.ofFn fun j : Fin d ↦ f j.succ (a j.succ + b j.succ)).prod
    calc
      (f 0 (a 0) * (List.ofFn fun j : Fin d ↦ f j.succ (a j.succ)).prod) *
          (f 0 (b 0) * (List.ofFn fun j : Fin d ↦ f j.succ (b j.succ)).prod)
        = (f 0 (a 0) * inl n_pull) * f 0 (b 0) *
            ((List.ofFn fun j : Fin d ↦ f j.succ (a j.succ)).prod *
            (List.ofFn fun j : Fin d ↦ f j.succ (b j.succ)).prod) := by
            calc _ = f 0 (a 0) *
                    ((List.ofFn fun j : Fin d ↦ f j.succ (a j.succ)).prod * f 0 (b 0)) *
                    (List.ofFn fun j : Fin d ↦ f j.succ (b j.succ)).prod := by group
              _ = _ := by rw [hpull]; group
      _ = (inl n_pull * inl n_ih) * (f 0 (a 0 + b 0) * P) := by
            rw [Subgroup.mem_center_iff.mp (hinl_center n_pull) (f 0 (a 0)), hih]
            calc inl n_pull * f 0 (a 0) * f 0 (b 0) * (inl n_ih * P)
                = inl n_pull * ((f 0 (a 0) * f 0 (b 0)) * inl n_ih) * P := by group
              _ = inl n_pull * (f 0 (a 0 + b 0) * inl n_ih) * P := by rw [hadd 0]
              _ = inl n_pull * (inl n_ih * f 0 (a 0 + b 0)) * P := by
                    rw [Subgroup.mem_center_iff.mp (hinl_center n_ih) (f 0 (a 0 + b 0))]
              _ = (inl n_pull * inl n_ih) * (f 0 (a 0 + b 0) * P) := by group
      _ = _ := by rw [← map_mul, hsplit]

open scoped commutatorElement in
/-- When the commutator `⁅x, y⁆` is central in `E`, commuting natural-number powers satisfies
$x^a y^b = [x, y]^{ab} y^b x^a$. -/
theorem central_commutator_pow {E : Type*} [Group E] {x y : E}
    (hc : ⁅x, y⁆ ∈ Subgroup.center E) (a b : ℕ) :
    x ^ a * y ^ b = ⁅x, y⁆ ^ (a * b) * y ^ b * x ^ a := by
  have left1 : ∀ k : ℕ, x ^ k * y = ⁅x, y⁆ ^ k * y * x ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hx : x * y = ⁅x, y⁆ * y * x := by simp [commutatorElement_def]
      have hcy : ⁅x, y⁆ * y = y * ⁅x, y⁆ := (Subgroup.mem_center_iff.mp hc y).symm
      calc x ^ (k + 1) * y = (x ^ k * y) * (⁅x, y⁆ * x) := by
              rw [pow_succ, mul_assoc, hx, hcy]; group
        _ = ⁅x, y⁆ ^ k * y * (x ^ k * ⁅x, y⁆) * x := by rw [ih]; group
        _ = ⁅x, y⁆ ^ (k + 1) * y * x ^ (k + 1) := by
              rw [Subgroup.mem_center_iff.mp hc (x ^ k), pow_succ ⁅x, y⁆, pow_succ x]
              calc ⁅x, y⁆ ^ k * y * (⁅x, y⁆ * x ^ k) * x
                  = ⁅x, y⁆ ^ k * (y * ⁅x, y⁆) * (x ^ k * x) := by group
                _ = (⁅x, y⁆ ^ k * ⁅x, y⁆) * y * (x ^ k * x) := by rw [← hcy]; group
  induction b with
  | zero => simp
  | succ b ih =>
    have hc_xa : ⁅x, y⁆ ^ a ∈ Subgroup.center E := Subgroup.pow_mem _ hc a
    calc x ^ a * y ^ (b + 1) = (x ^ a * y ^ b) * y := by rw [pow_succ, ← mul_assoc]
      _ = ⁅x, y⁆ ^ (a * b) * (y ^ b * ⁅x, y⁆ ^ a) * y * x ^ a := by
            rw [ih, mul_assoc, left1 a]; group
      _ = ⁅x, y⁆ ^ (a * (b + 1)) * y ^ (b + 1) * x ^ a := by
            rw [Subgroup.mem_center_iff.mp hc_xa (y ^ b), mul_add, mul_one, pow_add, pow_succ]
            group

end OrderedProductHelper

section FiniteHeisenberg

section Definitions

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- Under `TauCeti.trivialMulDistribMulAction`, any central extension `S` satisfies
`TauCeti.GroupExtension.InducesAction S`. -/
theorem IsCentral.inducesAction_trivial {N E H : Type*} [Group N] [Group E] [Group H]
    {S : GroupExtension N E H} (hcent : S.IsCentral) :
    TauCeti.GroupExtension.InducesAction S :=
  (TauCeti.GroupExtension.inducesAction_iff_smul_eq_self
    ((isCentral_iff S).mp hcent)).mpr TauCeti.trivialMulDistribMulAction_smul

/-- A central group extension $S : 1 \to N \to E \to H \to 1$ of commutative groups $N$ and $H$
*has a cup-product extension class* at level $p$ if $S$ is central and its cohomology class in
$H^2(H, N)$ belongs to `groupCohomology.cupTensorSubgroup p H N`. -/
def HasCupProductClass (p : ℕ) {N E H : Type} [CommGroup N] [Group E] [CommGroup H]
    (S : GroupExtension N E H) : Prop :=
  ∃ hcent : S.IsCentral, extClassAddEquivH2 H N (ExtClass.mk S hcent.inducesAction_trivial) ∈
    groupCohomology.cupTensorSubgroup p H N

lemma hasCupProductClass_def (p : ℕ) {N E H : Type} [CommGroup N] [Group E] [CommGroup H]
    (S : GroupExtension N E H) :
    S.HasCupProductClass p = (∃ hcent : S.IsCentral,
      extClassAddEquivH2 H N (ExtClass.mk S hcent.inducesAction_trivial) ∈
        groupCohomology.cupTensorSubgroup p H N) := rfl

@[grind =]
lemma hasCupProductClass_iff (p : ℕ) {N E H : Type} [CommGroup N] [Group E] [CommGroup H]
    {S : GroupExtension N E H} :
    S.HasCupProductClass p ↔ ∃ hcent : S.IsCentral,
      extClassAddEquivH2 H N (ExtClass.mk S hcent.inducesAction_trivial) ∈
        groupCohomology.cupTensorSubgroup p H N := Iff.rfl

/-- Invariance of `HasCupProductClass` across `GroupExtension.Equiv`. -/
theorem Equiv.hasCupProductClass_iff {p : ℕ} {N E E' H : Type} [CommGroup N] [Group E] [Group E']
    [CommGroup H] {S : GroupExtension N E H} {S' : GroupExtension N E' H} (e : S.Equiv S') :
    S.HasCupProductClass p ↔ S'.HasCupProductClass p :=
  ⟨fun ⟨hc, hm⟩ ↦ ⟨hc.of_equiv e, by rwa [← (ExtClass.mk_eq_mk_iff _ _ hc.inducesAction_trivial
    (hc.of_equiv e).inducesAction_trivial).mpr ⟨e⟩]⟩,
   fun ⟨hc, hm⟩ ↦ ⟨hc.of_equiv e.symm, by rwa [(ExtClass.mk_eq_mk_iff _ _
    (hc.of_equiv e.symm).inducesAction_trivial hc.inducesAction_trivial).mpr ⟨e⟩]⟩⟩

/-- Every cohomology class in `cupTensorSubgroup p H N` for an odd prime $p \neq 2$ is the
cohomology class of an alternating bimultiplicative factor set. -/
theorem exists_alternatingBilinear_of_mem_cupTensorSubgroup {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {H N : Type} [CommGroup H] [CommGroup N]
    {c : groupCohomology.H2 (Rep.ofMulDistribMulAction H N)}
    (hc : c ∈ groupCohomology.cupTensorSubgroup p H N) :
    ∃ B : H →* H →* N, IsAlternatingBilinearMap B ∧
      (TauCeti.FactorSet.ofBimultiplicative B
        TauCeti.trivialMulDistribMulAction_smul).cohomologyClass = c := by
  induction hc using AddSubgroup.closure_induction with
  | mem _ hx =>
    rcases hx with ⟨χ, ψ, n, hn, rfl⟩
    exact ⟨groupCohomology.antisymCupTensorBilinear χ ψ n hn,
      groupCohomology.isAlternating_antisymCupTensorBilinear χ ψ n hn,
      (groupCohomology.cohomologyClass_cupTensorFactorSet_eq_antisym hp χ ψ n hn).symm⟩
  | zero =>
    refine ⟨1, isAlternatingBilinearMap_one, ?_⟩
    rw [show TauCeti.FactorSet.ofBimultiplicative (1 : H →* H →* N)
      TauCeti.trivialMulDistribMulAction_smul = 1 from by ext ⟨_, _⟩; simp,
      TauCeti.FactorSet.cohomologyClass_one]
  | add _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨B₁, hB₁, rfl⟩; rcases ih₂ with ⟨B₂, hB₂, rfl⟩
    refine ⟨B₁ * B₂, hB₁.mul hB₂, ?_⟩
    rw [show TauCeti.FactorSet.ofBimultiplicative (B₁ * B₂)
      TauCeti.trivialMulDistribMulAction_smul =
      TauCeti.FactorSet.ofBimultiplicative B₁ TauCeti.trivialMulDistribMulAction_smul *
        TauCeti.FactorSet.ofBimultiplicative B₂ TauCeti.trivialMulDistribMulAction_smul from by
      ext ⟨_, _⟩; simp, TauCeti.FactorSet.cohomologyClass_mul]
  | neg _ _ ih =>
    rcases ih with ⟨B, hB, rfl⟩
    refine ⟨B⁻¹, hB.inv, ?_⟩
    rw [show TauCeti.FactorSet.ofBimultiplicative B⁻¹ TauCeti.trivialMulDistribMulAction_smul =
      (TauCeti.FactorSet.ofBimultiplicative B TauCeti.trivialMulDistribMulAction_smul)⁻¹ from by
      ext ⟨_, _⟩; simp, TauCeti.FactorSet.cohomologyClass_inv]

/-- For an odd prime $p \neq 2$, any central extension whose cohomology class lies in
`cupTensorSubgroup p H N` is represented by an alternating bilinear cocycle. -/
theorem IsAlternatingBilinearCocycle.of_hasCupProductClass {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {N E H : Type} [CommGroup N] [Group E] [CommGroup H] {S : GroupExtension N E H}
    (hS : S.HasCupProductClass p) : S.IsAlternatingBilinearCocycle := by
  rcases hS with ⟨hcent, hmem⟩
  obtain ⟨B, hB, hclass⟩ := exists_alternatingBilinear_of_mem_cupTensorSubgroup hp hmem
  let β := TauCeti.FactorSet.ofBimultiplicative B TauCeti.trivialMulDistribMulAction_smul
  refine ⟨B, hB, (ExtClass.mk_eq_mk_iff _ _ (TauCeti.GroupExtension.inducesAction_groupExtension β)
    hcent.inducesAction_trivial).mp ((extClassAddEquivH2 H N).injective ?_)⟩
  rw [extClassAddEquivH2_mk_of_section _ _ β.canonicalSection β.canonicalSection_one,
    TauCeti.GroupExtension.factorSet_canonicalSection]; exact hclass

end Definitions

section WeightAction

variable {p : ℕ} {N E H : Type*} [Group N] [Group E] [Group H]

/-- A group extension $S : 1 \to N \to E \to H \to 1$ *admits an $\mathbb{F}_p^\times$-weight action
of weight $-2$ on $N$ and weight $-1$ on $H$* if `(ZMod p)ˣ` acts on $E$ by group automorphisms
with $\alpha \cdot i(n) = i(n^{\alpha^2})$ and $\pi(\alpha \cdot e) = \pi(e)^\alpha$. -/
def HasFpUnitsWeightAction (p : ℕ) (S : GroupExtension N E H) : Prop :=
  ∃ act : MulDistribMulAction (ZMod p)ˣ E,
    (∀ (α : (ZMod p)ˣ) (n : N), (let _ := act; α • S.inl n) =
      S.inl (n ^ (ZMod.cast ((α ^ 2 : (ZMod p)ˣ) : ZMod p) : ℤ))) ∧
    (∀ (α : (ZMod p)ˣ) (e : E), S.rightHom (let _ := act; α • e) =
      S.rightHom e ^ (ZMod.cast (α : ZMod p) : ℤ))

lemma hasFpUnitsWeightAction_def (p : ℕ) (S : GroupExtension N E H) :
    S.HasFpUnitsWeightAction p = (∃ act : MulDistribMulAction (ZMod p)ˣ E,
      (∀ (α : (ZMod p)ˣ) (n : N), (let _ := act; α • S.inl n) =
        S.inl (n ^ (ZMod.cast ((α ^ 2 : (ZMod p)ˣ) : ZMod p) : ℤ))) ∧
      (∀ (α : (ZMod p)ˣ) (e : E), S.rightHom (let _ := act; α • e) =
        S.rightHom e ^ (ZMod.cast (α : ZMod p) : ℤ))) := rfl

@[grind =]
lemma hasFpUnitsWeightAction_iff {S : GroupExtension N E H} :
    S.HasFpUnitsWeightAction p ↔ ∃ act : MulDistribMulAction (ZMod p)ˣ E,
      (∀ (α : (ZMod p)ˣ) (n : N), (let _ := act; α • S.inl n) =
        S.inl (n ^ (ZMod.cast ((α ^ 2 : (ZMod p)ˣ) : ZMod p) : ℤ))) ∧
      (∀ (α : (ZMod p)ˣ) (e : E), S.rightHom (let _ := act; α • e) =
        S.rightHom e ^ (ZMod.cast (α : ZMod p) : ℤ)) := Iff.rfl

/-- Characterization of `HasFpUnitsWeightAction` via a homomorphism `(ZMod p)ˣ →* MulAut E`. -/
theorem hasFpUnitsWeightAction_iff_mulAut {S : GroupExtension N E H} :
    S.HasFpUnitsWeightAction p ↔ ∃ φ : (ZMod p)ˣ →* MulAut E,
      (∀ (α : (ZMod p)ˣ) (n : N),
        φ α (S.inl n) = S.inl (n ^ (ZMod.cast ((α ^ 2 : (ZMod p)ˣ) : ZMod p) : ℤ))) ∧
      (∀ (α : (ZMod p)ˣ) (e : E),
        S.rightHom (φ α e) = S.rightHom e ^ (ZMod.cast (α : ZMod p) : ℤ)) :=
  ⟨fun ⟨act, hi, hr⟩ ↦ by let _ := act; exact ⟨MulDistribMulAction.toMulAut (ZMod p)ˣ E, hi, hr⟩,
   fun ⟨φ, hi, hr⟩ ↦ ⟨MulDistribMulAction.compHom E φ, hi, hr⟩⟩

/-- Forward transfer of `HasFpUnitsWeightAction` across `GroupExtension.Equiv`. -/
theorem HasFpUnitsWeightAction.of_equiv {E' : Type*} [Group E']
    {S : GroupExtension N E H} {S' : GroupExtension N E' H}
    (hS : S.HasFpUnitsWeightAction p) (e : S.Equiv S') : S'.HasFpUnitsWeightAction p := by
  rw [hasFpUnitsWeightAction_iff_mulAut] at hS ⊢; rcases hS with ⟨φ, hinl, hrh⟩
  refine ⟨(MulAut.congr e.toMulEquiv).toMonoidHom.comp φ, fun α n ↦ ?_, fun α x ↦ ?_⟩
  · change e (φ α (e.symm (S'.inl n))) = _; rw [e.symm.map_inl, hinl, e.map_inl]
  · change S'.rightHom (e (φ α (e.symm x))) = _; rw [e.rightHom_map, hrh, e.symm.rightHom_map]

/-- Invariance of `HasFpUnitsWeightAction` across `GroupExtension.Equiv`. -/
theorem Equiv.hasFpUnitsWeightAction_iff {E' : Type*} [Group E']
    {S : GroupExtension N E H} {S' : GroupExtension N E' H} (e : S.Equiv S') :
    S.HasFpUnitsWeightAction p ↔ S'.HasFpUnitsWeightAction p :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

private lemma zpow_eq_of_pow_eq_one {G : Type*} [Group G] (hG : ∀ g : G, g ^ p = 1)
    (g : G) {a b : ℤ} (hab : (a : ZMod p) = (b : ZMod p)) : g ^ a = g ^ b := by
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) p).mp (by push_cast; exact sub_eq_zero.mpr hab)
    with ⟨k, hk⟩
  rw [eq_add_of_sub_eq' hk, zpow_add, zpow_mul, zpow_natCast, hG g, one_zpow, mul_one]

/-- For an odd prime $p \neq 2$ and a central extension $S : 1 \to N \to E \to H \to 1$ with
$\forall n \in N,\, n^p = 1$ and $\forall h \in H,\, h^p = 1$, `S.HasFpUnitsWeightAction p` implies
$\forall e \in E,\, e^p = 1$. -/
theorem pow_eq_one_of_hasFpUnitsWeightAction [Fact p.Prime] (hp : p ≠ 2)
    {S : GroupExtension N E H} (hcent : S.IsCentral) (hN : ∀ n : N, n ^ p = 1)
    (hH : ∀ h : H, h ^ p = 1) (hact : S.HasFpUnitsWeightAction p) (e : E) : e ^ p = 1 := by
  rw [hasFpUnitsWeightAction_iff_mulAut] at hact; rcases hact with ⟨φ, hinl, hrh⟩
  obtain ⟨n, hn⟩ := (S.rightHom_eq_one_iff (e ^ p)).mp (by rw [map_pow, hH (S.rightHom e)])
  have hcast_one : n ^ (ZMod.cast ((1 : (ZMod p)ˣ) : ZMod p) : ℤ) = n := by
    rw [Units.val_one, zpow_eq_of_pow_eq_one hN n (b := 1) (by simp), zpow_one]
  have lhs_eq : (φ (-1) e) ^ p = S.inl n := by
    rw [← map_pow, ← hn, hinl, show ((-1 : (ZMod p)ˣ) ^ 2 : (ZMod p)ˣ) = 1 by simp, hcast_one]
  obtain ⟨m, hm⟩ := (S.rightHom_eq_iff (φ (-1) e) e⁻¹).mp <| by
    rw [hrh, map_inv, zpow_eq_of_pow_eq_one hH (S.rightHom e) (b := -1) (by simp), zpow_neg_one]
  have rhs_eq : (φ (-1) e) ^ p = S.inl n⁻¹ := by
    rw [hm, Commute.mul_pow (hcent.inl_mul_comm m e⁻¹), ← map_pow, hN m, map_one, one_mul, inv_pow,
      ← hn, map_inv]
  have hn2 : n ^ 2 = 1 := by
    rw [sq]; nth_rw 2 [S.inl_injective (lhs_eq.symm.trans rhs_eq)]; exact mul_inv_cancel n
  have hdvd1 : orderOf n ∣ 1 :=
    ((Nat.coprime_primes Nat.prime_two Fact.out).mpr hp.symm).gcd_eq_one ▸
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hn2) (orderOf_dvd_of_pow_eq_one (hN n))
  rw [← hn, show n = 1 by simpa only [pow_one] using orderOf_dvd_iff_pow_eq_one.mp hdvd1, map_one]

end WeightAction

section WeightActionComm

private def zmodUnitsPowAut {p : ℕ} {G : Type*} [CommGroup G] (hG : ∀ g : G, g ^ p = 1) :
    (ZMod p)ˣ →* MulAut G where
  toFun u :=
    { toFun g := g ^ (ZMod.cast (u : ZMod p) : ℤ)
      invFun g := g ^ (ZMod.cast ((u⁻¹ : (ZMod p)ˣ) : ZMod p) : ℤ)
      left_inv g := by
        dsimp only; rw [← zpow_mul]
        exact (zpow_eq_of_pow_eq_one hG g (b := 1) (by push_cast; simp)).trans (zpow_one g)
      right_inv g := by
        dsimp only; rw [← zpow_mul]
        exact (zpow_eq_of_pow_eq_one hG g (b := 1) (by push_cast; simp)).trans (zpow_one g)
      map_mul' x y := mul_zpow x y _ }
  map_one' := MulEquiv.ext fun g ↦
    (zpow_eq_of_pow_eq_one hG g (b := 1) (by simp)).trans (zpow_one g)
  map_mul' u₁ u₂ := MulEquiv.ext fun g ↦
    (zpow_eq_of_pow_eq_one hG g (by push_cast; simp [mul_comm])).trans (zpow_mul g _ _)

/-- Any extension of groups of exponent dividing $p$ represented by an alternating bilinear cocycle
admits an $\mathbb{F}_p^\times$-weight action of weights $(-2, -1)$. -/
theorem IsAlternatingBilinearCocycle.hasFpUnitsWeightAction {p : ℕ} {N E H : Type*}
    [CommGroup N] [Group E] [CommGroup H] {S : GroupExtension N E H}
    (hN : ∀ n : N, n ^ p = 1) (hH : ∀ h : H, h ^ p = 1)
    (hS : S.IsAlternatingBilinearCocycle) : S.HasFpUnitsWeightAction p := by
  let _ := TauCeti.trivialMulDistribMulAction H N
  rcases hS with ⟨B, _, ⟨e⟩⟩
  let β := TauCeti.FactorSet.ofBimultiplicative B TauCeti.trivialMulDistribMulAction_smul
  let sqHom : (ZMod p)ˣ →* (ZMod p)ˣ :=
    { toFun α := α ^ 2, map_one' := one_pow 2, map_mul' α₁ α₂ := mul_pow α₁ α₂ 2 }
  let φ := bimultiplicativeWeightHom B ((zmodUnitsPowAut hN).comp sqHom) (zmodUnitsPowAut hH)
    fun α x y ↦ by
      dsimp only [zmodUnitsPowAut, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        MulEquiv.coe_mk, Equiv.coe_fn_mk, sqHom]
      rw [map_zpow (B _), map_zpow B, MonoidHom.zpow_apply, ← zpow_mul]
      exact zpow_eq_of_pow_eq_one hN (B x y) (by push_cast; simp [sq])
  refine HasFpUnitsWeightAction.of_equiv ?_ e
  rw [hasFpUnitsWeightAction_iff_mulAut]
  refine ⟨φ, fun α n ↦ ?_, fun α x ↦ ?_⟩
  · have hinl : ∀ z : N, β.groupExtension.inl z = β.inl z :=
      DFunLike.congr_fun (TauCeti.FactorSet.groupExtension_inl β)
    rw [hinl n, hinl]
    ext
    · simp only [φ, bimultiplicativeWeightHom_apply_left, MonoidHom.comp_apply, zmodUnitsPowAut,
        sqHom, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        TauCeti.FactorSet.inl_left]
    · simp only [φ, bimultiplicativeWeightHom_apply_right, zmodUnitsPowAut, MonoidHom.coe_mk,
        OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk, TauCeti.FactorSet.inl_right, one_zpow]
  · rw [TauCeti.FactorSet.groupExtension_rightHom, TauCeti.FactorSet.rightHom_apply,
      TauCeti.FactorSet.rightHom_apply]
    simp [φ, zmodUnitsPowAut]

end WeightActionComm

section OrderedProductSection

open scoped commutatorElement

private lemma hasCupProductClass_multiplicative_of_pow_eq_one {p : ℕ} [Fact p.Prime]
    {N E V : Type} [CommGroup N] [Group E] [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    {S : GroupExtension N E (Multiplicative V)} (hcent : S.IsCentral)
    (hN : ∀ n : N, n ^ p = 1) (hE : ∀ x : E, x ^ p = 1) : S.HasCupProductClass p := by
  classical
  let _ := TauCeti.trivialMulDistribMulAction (Multiplicative V) N
  let _ : Module (ZMod p) (Additive (Multiplicative (ZMod p))) :=
    (inferInstance : Module (ZMod p) (ZMod p))
  let d := Module.finrank (ZMod p) V
  let b : Module.Basis (Fin d) (ZMod p) V := Module.finBasis (ZMod p) V
  let χ : Fin d → (Multiplicative V →* Multiplicative (ZMod p)) := fun i ↦
    zmodLinearMapEquivMonoidHom p V (Multiplicative (ZMod p)) (b.coord i)
  choose x hx using fun i : Fin d ↦ S.rightHom_surjective (ofAdd (b i))
  have hdecomp : ∀ h : Multiplicative V,
      (List.ofFn fun i : Fin d ↦ (ofAdd (b i) : Multiplicative V) ^ (toAdd (χ i h)).val).prod = h :=
    fun h ↦ by
      rw [List.prod_ofFn]; apply toAdd.injective; rw [toAdd_prod]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (b.sum_equivFun (toAdd h))
      change _ = b.equivFun (toAdd h) i • b i
      rw [toAdd_pow, toAdd_ofAdd, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]; rfl
  let σ : S.Section :=
    { toFun h := (List.ofFn fun i : Fin d ↦ x i ^ (toAdd (χ i h)).val).prod
      rightInverse_rightHom h := by
        rw [map_list_prod, List.map_ofFn]
        simpa only [Function.comp_def, map_pow, hx] using hdecomp h }
  have hσ1 : σ 1 = 1 := by
    change (List.ofFn fun i : Fin d ↦ x i ^ (toAdd (χ i 1)).val).prod = 1
    simp_rw [show ∀ i : Fin d, (toAdd (χ i 1)).val = 0 from fun i ↦ by
      rw [map_one, toAdd_one, ZMod.val_zero], pow_zero]; simp
  choose ω hω using fun j k : Fin d ↦ (S.rightHom_eq_one_iff ⁅x j, x k⁆).mp
    (by rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm])
  have hpow_mod : ∀ (i : Fin d) (h₁ h₂ : Multiplicative V),
      x i ^ ((toAdd (χ i h₁)).val + (toAdd (χ i h₂)).val) =
        x i ^ (toAdd (χ i (h₁ * h₂))).val := fun i h₁ h₂ ↦ by
    rw [map_mul, toAdd_mul, ZMod.val_add]
    conv_lhs => rw [← Nat.mod_add_div ((toAdd (χ i h₁)).val + (toAdd (χ i h₂)).val) p]
    rw [pow_add, pow_mul, hE (x i), one_pow, mul_one]
  let termFS : Fin d × Fin d → TauCeti.FactorSet (Multiplicative V) N := fun pq ↦
    if pq.2 < pq.1 then groupCohomology.cupTensorFactorSet (χ pq.1) (χ pq.2) (ω pq.1 pq.2) (hN _)
    else 1
  let α_prod : TauCeti.FactorSet (Multiplicative V) N := Finset.univ.prod termFS
  have hfac_eq : TauCeti.GroupExtension.factorSet σ hσ1 hcent.inducesAction_trivial = α_prod := by
    refine TauCeti.FactorSet.ext fun ⟨h₁, h₂⟩ ↦ S.inl_injective ?_
    rw [TauCeti.GroupExtension.inl_factorSet]
    have hmul_σ : (σ h₁ : E) * σ h₂ = S.inl (α_prod (h₁, h₂)) * σ (h₁ * h₂) := by
      change (List.ofFn fun i : Fin d ↦ x i ^ (toAdd (χ i h₁)).val).prod *
          (List.ofFn fun i : Fin d ↦ x i ^ (toAdd (χ i h₂)).val).prod = _
      rw [orderedProd_mul_inl_gen S.inl hcent.inl_mem_center (fun i m ↦ x i ^ m)
        (fun i a b ↦ (pow_add (x i) a b).symm) (fun j k a b ↦ ω j k ^ (a * b))
        (fun j k a b _ ↦ by
          rw [central_commutator_pow (hω j k ▸ hcent.inl_mem_center _) a b, ← hω j k, map_pow])]
      refine congrArg₂ (· * ·) (congrArg S.inl ?_) (by simp_rw [hpow_mod]; rfl)
      have hprod_apply : ∀ s : Finset (Fin d × Fin d),
          (s.prod termFS) (h₁, h₂) = s.prod (fun pq ↦ termFS pq (h₁, h₂)) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, TauCeti.FactorSet.mul_apply, ih]
      rw [show α_prod (h₁, h₂) = (Finset.univ.prod termFS) (h₁, h₂) from rfl, hprod_apply]
      refine (Finset.prod_congr rfl fun pq _ ↦ ?_).symm
      change (if pq.2 < pq.1 then _ else (1 : TauCeti.FactorSet (Multiplicative V) N)) (h₁, h₂) = _
      split_ifs
      · rw [groupCohomology.cupTensorFactorSet_apply, groupCohomology.zmodPowHom_ofAdd_eq_pow_val,
          groupCohomology.cupCocycle_apply, ZMod.val_mul]; symm
        conv_lhs => rw [← Nat.mod_add_div ((toAdd (χ pq.1 h₁)).val * (toAdd (χ pq.2 h₂)).val) p]
        rw [pow_add, pow_mul, hN (ω pq.1 pq.2), one_pow, mul_one]
      · rw [TauCeti.FactorSet.one_apply]
    rw [hmul_σ, mul_inv_cancel_right]
  refine ⟨hcent, ?_⟩
  rw [extClassAddEquivH2_mk_of_section _ _ σ hσ1, hfac_eq]
  suffices hmem : ∀ s : Finset (Fin d × Fin d), (s.prod termFS).cohomologyClass ∈
      groupCohomology.cupTensorSubgroup p (Multiplicative V) N from hmem Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, TauCeti.FactorSet.cohomologyClass_one]; exact zero_mem _
  | insert pq s hpq ih =>
    rw [Finset.prod_insert hpq, TauCeti.FactorSet.cohomologyClass_mul]
    refine AddSubgroup.add_mem _ ?_ ih; split_ifs
    · exact groupCohomology.cohomologyClass_cupTensorFactorSet_mem _ _ _ _
    · rw [TauCeti.FactorSet.cohomologyClass_one]; exact zero_mem _

/-- Let $p$ be a prime and let $S : 1 \to N \to E \to H \to 1$ be a central extension where $H$ is
finite and $N$ and $E$ satisfy $\forall n \in N,\, n^p = 1$ and $\forall x \in E,\, x^p = 1$. Then
$S$ satisfies `S.HasCupProductClass p`. -/
theorem hasCupProductClass_of_pow_eq_one {p : ℕ} [Fact p.Prime]
    {N E H : Type} [CommGroup N] [Group E] [CommGroup H] [Finite H]
    {S : GroupExtension N E H} (hcent : S.IsCentral)
    (hN : ∀ n : N, n ^ p = 1) (hE : ∀ x : E, x ^ p = 1) : S.HasCupProductClass p := by
  have hH : ∀ h : H, h ^ p = 1 := fun h ↦ by
    obtain ⟨e, rfl⟩ := S.rightHom_surjective h; rw [← map_pow, hE e, map_one]
  let _ : Module (ZMod p) (Additive H) := AddCommGroup.zmodModule fun x ↦ by
    rw [← ofMul_toMul x, ← ofMul_pow, hH (Additive.toMul x), ofMul_one]
  have : Finite (Additive H) := ‹Finite H›
  exact hasCupProductClass_multiplicative_of_pow_eq_one (V := Additive H) hcent hN hE

end OrderedProductSection

section TFAEAndClosure

/-- **Four-way characterization of finite generalized Heisenberg extensions**: for an odd prime
$p \neq 2$ and a central extension $S : 1 \to N \to E \to H \to 1$ where $N$ and $H$ are finite
elementary abelian $p$-groups (`(⊤ : Subgroup N).IsElemAbelian p` and
`(⊤ : Subgroup H).IsElemAbelian p`), `IsAlternatingBilinearCocycle`, `HasCupProductClass p`,
`∀ x : E, x ^ p = 1`, and `HasFpUnitsWeightAction p` are equivalent. -/
theorem isHeisenberg_tfae {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {N E H : Type} [CommGroup N] [Group E] [CommGroup H] [Finite H]
    (S : GroupExtension N E H) (hcent : S.IsCentral)
    (hN : (⊤ : Subgroup N).IsElemAbelian p) (hH : (⊤ : Subgroup H).IsElemAbelian p) :
    List.TFAE [S.IsAlternatingBilinearCocycle, S.HasCupProductClass p,
      ∀ x : E, x ^ p = 1, S.HasFpUnitsWeightAction p] := by
  have hNp : ∀ n : N, n ^ p = 1 := fun n ↦ hN.pow_eq_one (Subgroup.mem_top n)
  have hHp : ∀ h : H, h ^ p = 1 := fun h ↦ hH.pow_eq_one (Subgroup.mem_top h)
  tfae_have 1 → 4 := fun h1 ↦ h1.hasFpUnitsWeightAction hNp hHp
  tfae_have 4 → 3 := fun h4 x ↦ pow_eq_one_of_hasFpUnitsWeightAction hp hcent hNp hHp h4 x
  tfae_have 3 → 2 := fun h3 ↦ hasCupProductClass_of_pow_eq_one hcent hNp h3
  tfae_have 2 → 1 := fun h2 ↦ IsAlternatingBilinearCocycle.of_hasCupProductClass hp h2
  tfae_finish

/-- Closure of `IsAlternatingBilinearCocycle` under geometric Baer sums (for the trivial action). -/
theorem isAlternatingBilinearCocycle_baerSum
    {N E₁ E₂ H : Type} [CommGroup N] [Group E₁] [Group E₂] [CommGroup H]
    [instAct : MulDistribMulAction H N] (htriv : ∀ (h : H) (n : N), h • n = n)
    {S₁ : GroupExtension N E₁ H} {S₂ : GroupExtension N E₂ H}
    (hact₁ : TauCeti.GroupExtension.InducesAction S₁)
    (hact₂ : TauCeti.GroupExtension.InducesAction S₂)
    (h₁ : S₁.IsAlternatingBilinearCocycle) (h₂ : S₂.IsAlternatingBilinearCocycle) :
    (baerSum hact₁ hact₂).IsAlternatingBilinearCocycle := by
  have heq_inst : instAct = TauCeti.trivialMulDistribMulAction H N := by ext h n; exact htriv h n
  subst heq_inst; let _ : MulDistribMulAction H N := TauCeti.trivialMulDistribMulAction H N
  rcases h₁ with ⟨B₁, hB₁, ⟨e₁⟩⟩; rcases h₂ with ⟨B₂, hB₂, ⟨e₂⟩⟩
  let β₁ := TauCeti.FactorSet.ofBimultiplicative B₁ TauCeti.trivialMulDistribMulAction_smul
  let β₂ := TauCeti.FactorSet.ofBimultiplicative B₂ TauCeti.trivialMulDistribMulAction_smul
  let β₁₂ := TauCeti.FactorSet.ofBimultiplicative (B₁ * B₂) TauCeti.trivialMulDistribMulAction_smul
  refine ⟨B₁ * B₂, hB₁.mul hB₂, (ExtClass.mk_eq_mk_iff (G := H) (M := N) _ _
    (TauCeti.GroupExtension.inducesAction_groupExtension β₁₂)
    (inducesAction_baerSum hact₁ hact₂)).mp ?_⟩
  rw [← ExtClass.mk_add_mk, ← (ExtClass.mk_eq_mk_iff _ _
      (TauCeti.GroupExtension.inducesAction_groupExtension β₁) hact₁).mpr ⟨e₁⟩,
    ← (ExtClass.mk_eq_mk_iff _ _
      (TauCeti.GroupExtension.inducesAction_groupExtension β₂) hact₂).mpr ⟨e₂⟩]
  refine (extClassAddEquivH2 H N).injective ?_
  rw [map_add, extClassAddEquivH2_mk_of_section _ _ β₁₂.canonicalSection β₁₂.canonicalSection_one,
    extClassAddEquivH2_mk_of_section _ _ β₁.canonicalSection β₁.canonicalSection_one,
    extClassAddEquivH2_mk_of_section _ _ β₂.canonicalSection β₂.canonicalSection_one,
    TauCeti.GroupExtension.factorSet_canonicalSection,
    TauCeti.GroupExtension.factorSet_canonicalSection,
    TauCeti.GroupExtension.factorSet_canonicalSection,
    show β₁₂ = β₁ * β₂ from by ext ⟨_, _⟩; simp [β₁₂, β₁, β₂],
    TauCeti.FactorSet.cohomologyClass_mul]

/-- Closure of `IsAlternatingBilinearCocycle` under contravariant pullback along $f : H' \to* H$. -/
theorem isAlternatingBilinearCocycle_pullback
    {N E H H' : Type*} [CommGroup N] [Group E] [CommGroup H] [CommGroup H']
    {S : GroupExtension N E H} (hS : S.IsAlternatingBilinearCocycle) (f : H' →* H) :
    (S.pullback f).IsAlternatingBilinearCocycle := by
  let _ := TauCeti.trivialMulDistribMulAction H N; let _ := TauCeti.trivialMulDistribMulAction H' N
  rcases hS with ⟨B, hB, ⟨e⟩⟩
  let β := TauCeti.FactorSet.ofBimultiplicative B TauCeti.trivialMulDistribMulAction_smul
  let β' := TauCeti.FactorSet.ofBimultiplicative (pullbackBilinearMap B f)
    TauCeti.trivialMulDistribMulAction_smul
  let mapExt : β'.Extension →* β.Extension :=
    { toFun x := ⟨x.left, f x.right⟩, map_one' := by ext <;> simp,
      map_mul' _ _ := by ext <;> simp [β, β'] }
  let liftE : β'.Extension →* E := e.toMonoidHom.comp mapExt
  have hcomm : S.rightHom.comp liftE = f.comp β'.groupExtension.rightHom := MonoidHom.ext fun x ↦ by
    change S.rightHom (e (mapExt x)) = f (β'.groupExtension.rightHom x)
    rw [e.rightHom_map]; simp [mapExt]
  refine ⟨pullbackBilinearMap B f, hB.pullback f, ⟨Equiv.ofMonoidHom
    (S.pullbackLift f liftE β'.groupExtension.rightHom hcomm) ?_
    (S.pullback_rightHom_comp_pullbackLift f liftE β'.groupExtension.rightHom hcomm)⟩⟩
  refine MonoidHom.ext fun n ↦ Subtype.ext ?_
  rw [MonoidHom.comp_apply, coe_pullbackLift_apply, coe_pullback_inl]
  refine Prod.ext ?_ (by simp); change e (mapExt (β'.groupExtension.inl n)) = S.inl n
  rw [show mapExt (β'.groupExtension.inl n) = β.groupExtension.inl n from by
    rw [TauCeti.FactorSet.groupExtension_inl, TauCeti.FactorSet.groupExtension_inl]
    ext <;> simp [mapExt]]
  exact e.map_inl n

/-- Closure of `IsAlternatingBilinearCocycle` under covariant pushout along an equivariant
homomorphism $g : N \to*[H] N'$ for trivial actions. -/
theorem isAlternatingBilinearCocycle_pushout
    {N N' E H : Type*} [CommGroup N] [CommGroup N'] [Group E] [CommGroup H]
    [instActN : MulDistribMulAction H N] [instActN' : MulDistribMulAction H N']
    (htrivN : ∀ (h : H) (n : N), h • n = n) (htrivN' : ∀ (h : H) (n' : N'), h • n' = n')
    {S : GroupExtension N E H} (hact : TauCeti.GroupExtension.InducesAction S)
    (hS : S.IsAlternatingBilinearCocycle) (g : N →*[H] N') :
    (S.pushout hact g).IsAlternatingBilinearCocycle := by
  have heqN : instActN = TauCeti.trivialMulDistribMulAction H N := by ext h n; exact htrivN h n
  have heqN' : instActN' = TauCeti.trivialMulDistribMulAction H N' := by
    ext h n'; exact htrivN' h n'
  subst heqN heqN'
  let _ : MulDistribMulAction H N := TauCeti.trivialMulDistribMulAction H N
  let _ : MulDistribMulAction H N' := TauCeti.trivialMulDistribMulAction H N'
  rcases hS with ⟨B, hB, ⟨e⟩⟩
  let β := TauCeti.FactorSet.ofBimultiplicative B TauCeti.trivialMulDistribMulAction_smul
  let β' := TauCeti.FactorSet.ofBimultiplicative (pushoutBilinearMap B g.toMonoidHom)
    TauCeti.trivialMulDistribMulAction_smul
  let mapExt : β.Extension →* β'.Extension :=
    { toFun x := ⟨g x.left, x.right⟩, map_one' := by ext <;> simp,
      map_mul' _ _ := by ext <;> simp [β, β'] }
  let fE : E →* β'.Extension := mapExt.comp e.symm.toMonoidHom
  have hconj : ∀ (x : E) (n' : N'), β'.groupExtension.inl (S.rightHom x • n') =
      fE x * β'.groupExtension.inl n' * (fE x)⁻¹ := fun x n' ↦ by
    rw [TauCeti.trivialMulDistribMulAction_smul, TauCeti.FactorSet.groupExtension_inl,
      Subgroup.mem_center_iff.mp (TauCeti.FactorSet.inl_range_le_center β'
        TauCeti.trivialMulDistribMulAction_smul ⟨n', rfl⟩) (fE x), mul_inv_cancel_right]
  have hagree : fE.comp S.inl = β'.groupExtension.inl.comp g.toMonoidHom := MonoidHom.ext fun n ↦ by
    change mapExt (e.symm (S.inl n)) = β'.groupExtension.inl (g n)
    rw [e.symm.map_inl, TauCeti.FactorSet.groupExtension_inl, TauCeti.FactorSet.groupExtension_inl]
    ext <;> simp [mapExt]
  let ψ : S.PushoutGroup hact g →* β'.Extension :=
    S.pushoutDesc hact g β'.groupExtension.inl fE hconj hagree
  have hrh_comp : β'.groupExtension.rightHom.comp ψ = (S.pushout hact g).rightHom :=
    MonoidHom.ext fun q ↦ Con.induction_on q fun x ↦ by
      change β'.groupExtension.rightHom (ψ (S.pushoutMk hact g x)) =
        (S.pushout hact g).rightHom (S.pushoutMk hact g x)
      rw [S.pushoutDesc_pushoutMk, pushout_rightHom_pushoutMk, map_mul,
        β'.groupExtension.rightHom_inl, one_mul,
        TauCeti.FactorSet.groupExtension_rightHom, TauCeti.FactorSet.rightHom_apply]
      have hrh := e.symm.rightHom_map x.right
      rw [TauCeti.FactorSet.groupExtension_rightHom, TauCeti.FactorSet.rightHom_apply] at hrh
      exact hrh
  exact ⟨pushoutBilinearMap B g.toMonoidHom, hB.pushout g.toMonoidHom,
    ⟨(Equiv.ofMonoidHom ψ (S.pushoutDesc_comp_inl hact g β'.groupExtension.inl fE hconj hagree)
      hrh_comp).symm⟩⟩

end TFAEAndClosure

section FiniteWitnesses

/-- The canonical central extension $1 \to R \to \mathrm{Heis}(R) \to R \times R \to 1$ of the
$3 \times 3$ unipotent Heisenberg group over a ring $R$. -/
def heisenbergCentralExtension (R : Type*) [Ring R] :
    GroupExtension (Multiplicative R) (TauCeti.HeisenbergGroup R) (Multiplicative (R × R)) where
  inl :=
    { toFun z := ⟨0, 0, toAdd z⟩, map_one' := by ext <;> simp, map_mul' _ _ := by ext <;> simp }
  rightHom := TauCeti.HeisenbergGroup.projXY
  inl_injective a b h := toAdd.injective (by simpa using congrArg TauCeti.HeisenbergGroup.z h)
  range_inl_eq_ker_rightHom := by
    rw [TauCeti.HeisenbergGroup.ker_projXY]; ext a
    simp only [MonoidHom.mem_range, MonoidHom.coe_mk, OneHom.coe_mk,
      TauCeti.HeisenbergGroup.mem_zAxis_iff]
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ ⟨rfl, rfl⟩, fun ⟨hx, hy⟩ ↦ ⟨ofAdd a.z, by ext <;> simp [hx, hy]⟩⟩
  rightHom_surjective v := ⟨⟨(toAdd v).1, (toAdd v).2, 0⟩, by simp⟩

@[simp, grind =]
lemma heisenbergCentralExtension_inl_apply {R : Type*} [Ring R] (z : Multiplicative R) :
    (heisenbergCentralExtension R).inl z = ⟨0, 0, toAdd z⟩ := rfl

@[simp, grind =]
lemma heisenbergCentralExtension_rightHom {R : Type*} [Ring R] :
    (heisenbergCentralExtension R).rightHom = TauCeti.HeisenbergGroup.projXY := rfl

/-- `heisenbergCentralExtension R` is central for every ring $R$. -/
theorem isCentral_heisenbergCentralExtension (R : Type*) [Ring R] :
    (heisenbergCentralExtension R).IsCentral := by
  rw [isCentral_iff]; rintro _ ⟨z, rfl⟩
  exact TauCeti.HeisenbergGroup.zAxis_le_center
    (TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩)

/-- Over a nontrivial ring $R$, `heisenbergCentralExtension R` does not split. -/
theorem isEmpty_splitting_heisenbergCentralExtension (R : Type*) [Ring R] [Nontrivial R] :
    IsEmpty (heisenbergCentralExtension R).Splitting := by
  refine ⟨fun s ↦ ?_⟩
  let u : Multiplicative (R × R) := ofAdd (1, 0); let v : Multiplicative (R × R) := ofAdd (0, 1)
  have huv : u * v = v * u := toAdd.injective (by simp [u, v])
  have hsu : ((s u).x, (s u).y) = (1, 0) := ofAdd.injective
    (by simpa only [heisenbergCentralExtension_rightHom, TauCeti.HeisenbergGroup.projXY_apply] using
      s.rightHom_splitting u)
  have hsv : ((s v).x, (s v).y) = (0, 1) := ofAdd.injective
    (by simpa only [heisenbergCentralExtension_rightHom, TauCeti.HeisenbergGroup.projXY_apply] using
      s.rightHom_splitting v)
  have hz := congrArg TauCeti.HeisenbergGroup.z (by rw [← map_mul, huv, map_mul] : s u * s v = _)
  simp only [TauCeti.HeisenbergGroup.mul_z, (Prod.mk.inj hsu).1, (Prod.mk.inj hsu).2,
    (Prod.mk.inj hsv).1, (Prod.mk.inj hsv).2, mul_one, mul_zero, add_zero] at hz
  exact one_ne_zero (add_left_cancel (hz.trans (by rw [add_comm, add_zero])))

/-- For every odd prime $p \neq 2$, every element of `TauCeti.HeisenbergGroup (ZMod p)` has $p$-th
power $1$. -/
theorem heisenbergGroup_zmod_pow_eq_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (a : TauCeti.HeisenbergGroup (ZMod p)) : a ^ p = 1 := by
  rcases (Fact.out : p.Prime).even_sub_one hp with ⟨k, hk⟩
  have hdvd : p ∣ p.choose 2 := by
    rw [Nat.choose_two_right, hk, ← two_mul, mul_left_comm, Nat.mul_div_cancel_left _ (by decide)]
    exact dvd_mul_right p k
  rw [TauCeti.HeisenbergGroup.pow_eq]
  ext <;> simp [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd]

/-- Positive non-vacuity witness: for any odd prime $p \neq 2$, the non-split central extension
`heisenbergCentralExtension (ZMod p)` satisfies `IsAlternatingBilinearCocycle`. -/
theorem isAlternatingBilinearCocycle_heisenbergCentralExtension {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) : (heisenbergCentralExtension (ZMod p)).IsAlternatingBilinearCocycle :=
  IsAlternatingBilinearCocycle.of_hasCupProductClass hp
    (hasCupProductClass_of_pow_eq_one (isCentral_heisenbergCentralExtension (ZMod p))
      (fun n ↦ (Subgroup.isElemAbelian_top_multiplicative p (ZMod p)).pow_eq_one
        (Subgroup.mem_top n)) (heisenbergGroup_zmod_pow_eq_one hp))

/-- `TauCeti.zmodFourExtension` is a central extension of `Multiplicative (ZMod 2)` by itself. -/
theorem isCentral_zmodFourExtension : TauCeti.zmodFourExtension.IsCentral := by
  rw [isCentral_iff]; intro x _; rw [Subgroup.mem_center_iff]; exact fun g ↦ mul_comm g x

/-- Sharpness at $p = 2$, part (1): `TauCeti.zmodFourExtension` satisfies
`HasFpUnitsWeightAction 2` because `(ZMod 2)ˣ` is trivial. -/
theorem hasFpUnitsWeightAction_zmodFourExtension :
    TauCeti.zmodFourExtension.HasFpUnitsWeightAction 2 := by
  rw [hasFpUnitsWeightAction_iff_mulAut]
  have hc1 : (ZMod.cast (((1 : (ZMod 2)ˣ) : ZMod 2)) : ℤ) = 1 := by decide
  refine ⟨1, fun α n ↦ ?_, fun α e ↦ ?_⟩ <;> rcases Subsingleton.elim α 1 with rfl
  · rw [one_pow, hc1, zpow_one, MonoidHom.one_apply, MulAut.one_apply]
  · rw [hc1, zpow_one, MonoidHom.one_apply, MulAut.one_apply]

/-- Sharpness at $p = 2$, part (2): `TauCeti.zmodFourExtension` also satisfies
`HasCupProductClass 2` (its class in $H^2(\mathbb{Z}/2\mathbb{Z}, \mathbb{Z}/2\mathbb{Z})$ is the
cup square $\mathrm{id} \smile \mathrm{id}$). -/
theorem hasCupProductClass_zmodFourExtension :
    TauCeti.zmodFourExtension.HasCupProductClass 2 := by
  let _ := TauCeti.trivialMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  refine ⟨isCentral_zmodFourExtension, ?_⟩
  let σ : TauCeti.zmodFourExtension.Section :=
    { toFun y := ofAdd ((toAdd y).val : ZMod 4)
      rightInverse_rightHom y := by rw [TauCeti.zmodFourExtension_rightHom]; revert y; decide }
  have hσ1 : σ 1 = 1 := by decide
  have hn : (ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
  have hfac : TauCeti.GroupExtension.factorSet σ hσ1
      isCentral_zmodFourExtension.inducesAction_trivial =
    groupCohomology.cupTensorFactorSet (MonoidHom.id _) (MonoidHom.id _) (ofAdd 1) hn := by
    refine TauCeti.FactorSet.ext fun ⟨x, y⟩ ↦ TauCeti.zmodFourExtension.inl_injective ?_
    rw [TauCeti.GroupExtension.inl_factorSet, groupCohomology.cupTensorFactorSet_apply,
      groupCohomology.zmodPowHom_ofAdd_eq_pow_val, groupCohomology.cupCocycle_apply,
      TauCeti.zmodFourExtension_inl, AddMonoidHom.toMultiplicative_apply_apply,
      ZMod.mulCastHom_apply]
    change ofAdd ((toAdd x).val : ZMod 4) * ofAdd ((toAdd y).val : ZMod 4) *
      (ofAdd ((toAdd (x * y)).val : ZMod 4))⁻¹ = _; revert x y; decide
  rw [extClassAddEquivH2_mk_of_section _ _ σ hσ1, hfac]
  exact groupCohomology.cohomologyClass_cupTensorFactorSet_mem _ _ _ _

/-- Sharpness at $p = 2$, part (3): `Multiplicative (ZMod 4)` does not have exponent dividing
$2$. -/
theorem not_forall_sq_eq_one_zmodFour : ¬ ∀ x : Multiplicative (ZMod 4), x ^ 2 = 1 := by decide

/-- Sharpness at $p = 2$, part (4): `TauCeti.zmodFourExtension` is not represented by an
alternating bilinear cocycle, witnessing that $p \neq 2$ is sharp in `isHeisenberg_tfae`. -/
theorem not_isAlternatingBilinearCocycle_zmodFourExtension :
    ¬ TauCeti.zmodFourExtension.IsAlternatingBilinearCocycle :=
  fun hS ↦ not_forall_sq_eq_one_zmodFour (hS.pow_eq_one (by decide) (by decide))

end FiniteWitnesses

end FiniteHeisenberg

end GroupExtension

end
