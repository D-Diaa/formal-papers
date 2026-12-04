module

public import PaperLib.GroupTheory.PGroup.HeisenbergExtension
public import TauCeti.NumberTheory.Padics.PadicIntegers
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic

import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Generalized $p$-adic Heisenberg Extensions and Mod-$p$ Reduction

This module develops generalized $p$-adic and profinite Heisenberg central extensions on top of
`PaperLib.GroupTheory.PGroup.HeisenbergExtension`, `Mathlib`, and `TauCeti`: $R$-bilinear factor
sets, $p$-adic antisymmetrization for odd primes $p \neq 2$, $\mathbb{Z}_p^\times$-weight actions,
the unconditional structure theorem `isPadicAlternatingBilinearCocycle_of_profinite` for profinite
central extensions of finite-rank free $\mathbb{Z}_p$-modules, existence and uniqueness of mod-$p$
Heisenberg reductions, and nontrivial witnesses on `TauCeti.HeisenbergGroup ℤ_[p]`.

## Main declarations

- `GroupExtension.bilinearToMonoidHom`, `GroupExtension.bilinearFactorSet`,
  `GroupExtension.IsPadicAlternatingBilinearCocycle`, `GroupExtension.HasPadicUnitsWeightAction`.
- `GroupExtension.padicAltBilinearMap`, `GroupExtension.padicBilinearAntisymEquiv`,
  `GroupExtension.isPadicAlternatingBilinearCocycle_bilinearFactorSet`,
  `GroupExtension.hasPadicUnitsWeightAction_bilinearFactorSet`,
  `GroupExtension.IsPadicAlternatingBilinearCocycle.hasPadicUnitsWeightAction`.
- `GroupExtension.isPadicAlternatingBilinearCocycle_of_profinite`,
  `GroupExtension.isPadicAlternatingBilinearCocycle_of_profinite_equiv`.
- `GroupExtension.altBilinearModPEquiv`, `GroupExtension.IsModPHeisenbergReduction`,
  `GroupExtension.exists_isModPHeisenbergReduction`,
  `GroupExtension.IsModPHeisenbergReduction.nonempty_equiv`, `GroupExtension.piPadicToZModHom`,
  `GroupExtension.exists_isModPHeisenbergReduction_of_profinite`.
- `GroupExtension.heisenbergBilinearMap`, `GroupExtension.bilinearFactorSetHeisenbergEquiv`,
  `GroupExtension.isPadicAlternatingBilinearCocycle_heisenbergCentralExtension`,
  `GroupExtension.hasPadicUnitsWeightAction_heisenbergCentralExtension`,
  `GroupExtension.isModPHeisenbergReduction_heisenbergCentralExtension`.
-/

@[expose] public section

open Multiplicative

namespace GroupExtension

section RingBilinear

variable {R H N : Type*} [CommSemiring R] [AddCommGroup H] [Module R H] [AddCommGroup N]
  [Module R N]

/-- Multiplicative bimultiplicative homomorphism attached to an $R$-bilinear map
`B : H →ₗ[R] H →ₗ[R] N` over a commutative semiring $R$. -/
def bilinearToMonoidHom (B : H →ₗ[R] H →ₗ[R] N) :
    Multiplicative H →* Multiplicative H →* Multiplicative N where
  toFun x :=
    { toFun y := ofAdd (B (toAdd x) (toAdd y)), map_one' := by simp,
      map_mul' _ _ := by rw [toAdd_mul, map_add, ofAdd_add] }
  map_one' := MonoidHom.ext fun y ↦ by change ofAdd (B (toAdd 1) (toAdd y)) = 1; simp
  map_mul' x₁ x₂ := MonoidHom.ext fun y ↦ by
    change ofAdd (B (toAdd (x₁ * x₂)) (toAdd y)) =
      ofAdd (B (toAdd x₁) (toAdd y)) * ofAdd (B (toAdd x₂) (toAdd y))
    rw [toAdd_mul, map_add, LinearMap.add_apply, ofAdd_add]

@[simp, grind =]
lemma bilinearToMonoidHom_apply (B : H →ₗ[R] H →ₗ[R] N) (x y : Multiplicative H) :
    bilinearToMonoidHom B x y = ofAdd (B (toAdd x) (toAdd y)) := rfl

lemma isAlternatingBilinearMap_bilinearToMonoidHom_iff (B : H →ₗ[R] H →ₗ[R] N) :
    IsAlternatingBilinearMap (bilinearToMonoidHom B) ↔ ∀ h : H, B h h = 0 := by
  simp only [isAlternatingBilinearMap_iff, bilinearToMonoidHom_apply, ofAdd_eq_one]
  exact ⟨fun h x ↦ by simpa using h (ofAdd x), fun h x ↦ h (toAdd x)⟩

attribute [local instance] TauCeti.trivialMulDistribMulAction in
/-- Factor set on `Multiplicative H` valued in `Multiplicative N` attached to an $R$-bilinear map
`B : H →ₗ[R] H →ₗ[R] N` (for the trivial action). -/
def bilinearFactorSet (B : H →ₗ[R] H →ₗ[R] N) :
    TauCeti.FactorSet (Multiplicative H) (Multiplicative N) :=
  TauCeti.FactorSet.ofBimultiplicative (bilinearToMonoidHom B)
    TauCeti.trivialMulDistribMulAction_smul

attribute [local instance] TauCeti.trivialMulDistribMulAction in
lemma bilinearFactorSet_def (B : H →ₗ[R] H →ₗ[R] N) :
    bilinearFactorSet B = TauCeti.FactorSet.ofBimultiplicative (bilinearToMonoidHom B)
      TauCeti.trivialMulDistribMulAction_smul := rfl

@[simp, grind =]
lemma bilinearFactorSet_apply (B : H →ₗ[R] H →ₗ[R] N) (xy : Multiplicative H × Multiplicative H) :
    bilinearFactorSet B xy = ofAdd (B (toAdd xy.1) (toAdd xy.2)) := by
  let _ := TauCeti.trivialMulDistribMulAction (Multiplicative H) (Multiplicative N)
  rw [bilinearFactorSet_def, TauCeti.FactorSet.ofBimultiplicative_apply, bilinearToMonoidHom_apply]

end RingBilinear

section PadicDefs

variable (p : ℕ) [Fact p.Prime] {N E H : Type*} [AddCommGroup N] [Module ℤ_[p] N] [Group E]
  [AddCommGroup H] [Module ℤ_[p] H]

attribute [local instance] TauCeti.trivialMulDistribMulAction in
/-- A central extension of `Multiplicative H` by `Multiplicative N` (for $\mathbb{Z}_p$-modules
$N, H$) is *represented by an alternating $\mathbb{Z}_p$-bilinear cocycle* if it is equivalent to
`(bilinearFactorSet B).groupExtension` for some $B : H \to_{\mathbb{Z}_p} H \to_{\mathbb{Z}_p} N$
with $\forall h,\, B(h, h) = 0$. -/
def IsPadicAlternatingBilinearCocycle
    (S : GroupExtension (Multiplicative N) E (Multiplicative H)) : Prop :=
  ∃ B : H →ₗ[ℤ_[p]] H →ₗ[ℤ_[p]] N, (∀ h : H, B h h = 0) ∧
    Nonempty ((bilinearFactorSet (R := ℤ_[p]) B).groupExtension.Equiv S)

/-- A group extension $S : 1 \to N \to E \to H \to 1$ of $\mathbb{Z}_p$-modules *admits a
$\mathbb{Z}_p^\times$-weight action of weight $-2$ on $N$ and weight $-1$ on $H$* if `ℤ_[p]ˣ` acts
on $E$ by group automorphisms with $\alpha \cdot i(n) = i(\alpha^2 \cdot n)$ and
$\pi(\alpha \cdot e) = \alpha \cdot \pi(e)$. -/
def HasPadicUnitsWeightAction
    (S : GroupExtension (Multiplicative N) E (Multiplicative H)) : Prop :=
  ∃ act : MulDistribMulAction ℤ_[p]ˣ E,
    (∀ (α : ℤ_[p]ˣ) (n : N), (let _ := act; α • S.inl (ofAdd n)) =
      S.inl (ofAdd (((α ^ 2 : ℤ_[p]ˣ) : ℤ_[p]) • n))) ∧
    (∀ (α : ℤ_[p]ˣ) (e : E), S.rightHom (let _ := act; α • e) =
      ofAdd ((α : ℤ_[p]) • toAdd (S.rightHom e)))

end PadicDefs

section PadicLemmas

variable {p : ℕ} [Fact p.Prime] {N E H : Type*} [AddCommGroup N] [Module ℤ_[p] N] [Group E]
  [AddCommGroup H] [Module ℤ_[p] H]

section TrivialAction

attribute [local instance] TauCeti.trivialMulDistribMulAction

lemma isPadicAlternatingBilinearCocycle_def
    (S : GroupExtension (Multiplicative N) E (Multiplicative H)) :
    S.IsPadicAlternatingBilinearCocycle p =
      (∃ B : H →ₗ[ℤ_[p]] H →ₗ[ℤ_[p]] N, (∀ h : H, B h h = 0) ∧
        Nonempty ((bilinearFactorSet (R := ℤ_[p]) B).groupExtension.Equiv S)) := rfl

@[grind =]
lemma isPadicAlternatingBilinearCocycle_iff
    {S : GroupExtension (Multiplicative N) E (Multiplicative H)} :
    S.IsPadicAlternatingBilinearCocycle p ↔
      ∃ B : H →ₗ[ℤ_[p]] H →ₗ[ℤ_[p]] N, (∀ h : H, B h h = 0) ∧
        Nonempty ((bilinearFactorSet (R := ℤ_[p]) B).groupExtension.Equiv S) := Iff.rfl

/-- Every extension satisfying `IsPadicAlternatingBilinearCocycle p` also satisfies
`IsAlternatingBilinearCocycle`. -/
theorem IsPadicAlternatingBilinearCocycle.isAlternatingBilinearCocycle
    {S : GroupExtension (Multiplicative N) E (Multiplicative H)}
    (hS : S.IsPadicAlternatingBilinearCocycle p) : S.IsAlternatingBilinearCocycle := by
  rcases hS with ⟨B, hB, ⟨e⟩⟩
  exact ⟨bilinearToMonoidHom (R := ℤ_[p]) B,
    (isAlternatingBilinearMap_bilinearToMonoidHom_iff B).mpr hB, ⟨e⟩⟩

/-- Invariance of `IsPadicAlternatingBilinearCocycle` across `GroupExtension.Equiv`. -/
theorem Equiv.isPadicAlternatingBilinearCocycle_iff {E' : Type*} [Group E']
    {S : GroupExtension (Multiplicative N) E (Multiplicative H)}
    {S' : GroupExtension (Multiplicative N) E' (Multiplicative H)} (e : S.Equiv S') :
    S.IsPadicAlternatingBilinearCocycle p ↔ S'.IsPadicAlternatingBilinearCocycle p :=
  ⟨fun ⟨B, hB, ⟨e₀⟩⟩ ↦ ⟨B, hB, ⟨e₀.trans e⟩⟩, fun ⟨B, hB, ⟨e₀⟩⟩ ↦ ⟨B, hB, ⟨e₀.trans e.symm⟩⟩⟩

/-- Antisymmetrized $\mathbb{Z}_p$-bilinear map
$B_{\mathrm{alt}}(h_1, h_2) \coloneqq \frac{1}{2}(B(h_1, h_2) - B(h_2, h_1))$ for $p \neq 2$. -/
noncomputable def padicAltBilinearMap (hp : p ≠ 2) (B : H →ₗ[ℤ_[p]] H →ₗ[ℤ_[p]] N) :
    H →ₗ[ℤ_[p]] H →ₗ[ℤ_[p]] N :=
  (((PadicInt.isUnit_two (p := p) hp).unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (B - B.flip)

@[simp]
lemma padicAltBilinearMap_self (hp : p ≠ 2) (B : H →ₗ[ℤ_[p]] H →ₗ[ℤ_[p]] N) (h : H) :
    padicAltBilinearMap hp B h h = 0 := by simp [padicAltBilinearMap]

/-- For an odd prime $p \neq 2$, rescaling by $h \mapsto -\frac{1}{2} B(h, h)$ gives an explicit
equivalence between `(bilinearFactorSet B).groupExtension` and
`(bilinearFactorSet (padicAltBilinearMap hp B)).groupExtension`. -/
noncomputable def padicBilinearAntisymEquiv (hp : p ≠ 2) (B : H →ₗ[ℤ_[p]] H →ₗ[ℤ_[p]] N) :
    (bilinearFactorSet (R := ℤ_[p]) B).groupExtension.Equiv
      (bilinearFactorSet (R := ℤ_[p]) (padicAltBilinearMap hp B)).groupExtension := by
  let half : ℤ_[p] := (((PadicInt.isUnit_two (p := p) hp).unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  have h2 : (2 : ℤ_[p]) * half = 1 :=
    mul_comm half 2 ▸ Units.inv_mul (PadicInt.isUnit_two (p := p) hp).unit
  refine TauCeti.FactorSet.rescaleEquiv (bilinearFactorSet (R := ℤ_[p]) B)
    (bilinearFactorSet (R := ℤ_[p]) (padicAltBilinearMap hp B))
    (fun x ↦ ofAdd (-(half • B (toAdd x) (toAdd x)))) fun x y ↦ ?_
  rw [TauCeti.trivialMulDistribMulAction_smul]; apply toAdd.injective
  simp only [bilinearFactorSet_apply, padicAltBilinearMap, toAdd_mul, toAdd_ofAdd,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.flip_apply, map_add, LinearMap.add_apply]
  have htwo : half • B (toAdd x) (toAdd y) + half • B (toAdd x) (toAdd y) =
      B (toAdd x) (toAdd y) := by
    rw [← add_smul, ← two_mul, mul_smul, ← mul_smul (2 : ℤ_[p]) half, h2, one_smul]
  nth_rw 1 [← htwo]; simp only [smul_add, smul_sub]; abel

/-- For $p \neq 2$, `(bilinearFactorSet B).groupExtension` satisfies
`IsPadicAlternatingBilinearCocycle p` for every $\mathbb{Z}_p$-bilinear map $B$. -/
theorem isPadicAlternatingBilinearCocycle_bilinearFactorSet (hp : p ≠ 2)
    (B : H →ₗ[ℤ_[p]] H →ₗ[ℤ_[p]] N) :
    (bilinearFactorSet (R := ℤ_[p]) B).groupExtension.IsPadicAlternatingBilinearCocycle p :=
  ⟨padicAltBilinearMap hp B, padicAltBilinearMap_self hp B,
    ⟨(padicBilinearAntisymEquiv hp B).symm⟩⟩

end TrivialAction

lemma hasPadicUnitsWeightAction_def (S : GroupExtension (Multiplicative N) E (Multiplicative H)) :
    S.HasPadicUnitsWeightAction p = (∃ act : MulDistribMulAction ℤ_[p]ˣ E,
      (∀ (α : ℤ_[p]ˣ) (n : N), (let _ := act; α • S.inl (ofAdd n)) =
        S.inl (ofAdd (((α ^ 2 : ℤ_[p]ˣ) : ℤ_[p]) • n))) ∧
      (∀ (α : ℤ_[p]ˣ) (e : E), S.rightHom (let _ := act; α • e) =
        ofAdd ((α : ℤ_[p]) • toAdd (S.rightHom e)))) := rfl

@[grind =]
lemma hasPadicUnitsWeightAction_iff {S : GroupExtension (Multiplicative N) E (Multiplicative H)} :
    S.HasPadicUnitsWeightAction p ↔ ∃ act : MulDistribMulAction ℤ_[p]ˣ E,
      (∀ (α : ℤ_[p]ˣ) (n : N), (let _ := act; α • S.inl (ofAdd n)) =
        S.inl (ofAdd (((α ^ 2 : ℤ_[p]ˣ) : ℤ_[p]) • n))) ∧
      (∀ (α : ℤ_[p]ˣ) (e : E), S.rightHom (let _ := act; α • e) =
        ofAdd ((α : ℤ_[p]) • toAdd (S.rightHom e))) := Iff.rfl

/-- Characterization of `HasPadicUnitsWeightAction` via `ℤ_[p]ˣ →* MulAut E`. -/
theorem hasPadicUnitsWeightAction_iff_mulAut
    {S : GroupExtension (Multiplicative N) E (Multiplicative H)} :
    S.HasPadicUnitsWeightAction p ↔ ∃ φ : ℤ_[p]ˣ →* MulAut E,
      (∀ (α : ℤ_[p]ˣ) (n : N),
        φ α (S.inl (ofAdd n)) = S.inl (ofAdd (((α ^ 2 : ℤ_[p]ˣ) : ℤ_[p]) • n))) ∧
      (∀ (α : ℤ_[p]ˣ) (e : E),
        S.rightHom (φ α e) = ofAdd ((α : ℤ_[p]) • toAdd (S.rightHom e))) :=
  ⟨fun ⟨act, hi, hr⟩ ↦ by let _ := act; exact ⟨MulDistribMulAction.toMulAut ℤ_[p]ˣ E, hi, hr⟩,
   fun ⟨φ, hi, hr⟩ ↦ ⟨MulDistribMulAction.compHom E φ, hi, hr⟩⟩

/-- Forward transfer of `HasPadicUnitsWeightAction` across `GroupExtension.Equiv`. -/
theorem HasPadicUnitsWeightAction.of_equiv {E' : Type*} [Group E']
    {S : GroupExtension (Multiplicative N) E (Multiplicative H)}
    {S' : GroupExtension (Multiplicative N) E' (Multiplicative H)}
    (hS : S.HasPadicUnitsWeightAction p) (e : S.Equiv S') : S'.HasPadicUnitsWeightAction p := by
  rw [hasPadicUnitsWeightAction_iff_mulAut] at hS ⊢; rcases hS with ⟨φ, hinl, hrh⟩
  refine ⟨(MulAut.congr e.toMulEquiv).toMonoidHom.comp φ, fun α n ↦ ?_, fun α x ↦ ?_⟩
  · change e (φ α (e.symm (S'.inl (ofAdd n)))) = _; rw [e.symm.map_inl, hinl, e.map_inl]
  · change S'.rightHom (e (φ α (e.symm x))) = _; rw [e.rightHom_map, hrh, e.symm.rightHom_map]

/-- Invariance of `HasPadicUnitsWeightAction` across `GroupExtension.Equiv`. -/
theorem Equiv.hasPadicUnitsWeightAction_iff {E' : Type*} [Group E']
    {S : GroupExtension (Multiplicative N) E (Multiplicative H)}
    {S' : GroupExtension (Multiplicative N) E' (Multiplicative H)} (e : S.Equiv S') :
    S.HasPadicUnitsWeightAction p ↔ S'.HasPadicUnitsWeightAction p :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

private noncomputable def padicUnitsSmulAut {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] :
    ℤ_[p]ˣ →* MulAut (Multiplicative M) where
  toFun u :=
    { toFun x := ofAdd ((u : ℤ_[p]) • toAdd x)
      invFun x := ofAdd (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • toAdd x)
      left_inv x := by simp [smul_smul]
      right_inv x := by simp [smul_smul]
      map_mul' x y := by rw [toAdd_mul, smul_add, ofAdd_add] }
  map_one' := MulEquiv.ext fun x ↦ by simp
  map_mul' u₁ u₂ := MulEquiv.ext fun x ↦ by simp [mul_smul]

/-- Every central extension represented by a $\mathbb{Z}_p$-bilinear cocycle admits a
$\mathbb{Z}_p^\times$-weight action of weight $-2$ on $N$ and weight $-1$ on $H$. -/
theorem hasPadicUnitsWeightAction_bilinearFactorSet (B : H →ₗ[ℤ_[p]] H →ₗ[ℤ_[p]] N) :
    let _ := TauCeti.trivialMulDistribMulAction (Multiplicative H) (Multiplicative N)
    (bilinearFactorSet (R := ℤ_[p]) B).groupExtension.HasPadicUnitsWeightAction p := by
  let _ := TauCeti.trivialMulDistribMulAction (Multiplicative H) (Multiplicative N)
  let β := bilinearFactorSet (R := ℤ_[p]) B
  let sqHom : ℤ_[p]ˣ →* ℤ_[p]ˣ :=
    { toFun α := α ^ 2, map_one' := one_pow 2, map_mul' α₁ α₂ := mul_pow α₁ α₂ 2 }
  let φ := bimultiplicativeWeightHom (bilinearToMonoidHom (R := ℤ_[p]) B)
    ((padicUnitsSmulAut (p := p)).comp sqHom) (padicUnitsSmulAut (p := p))
    fun α x y ↦ by
      dsimp only [padicUnitsSmulAut, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        MulEquiv.coe_mk, Equiv.coe_fn_mk, sqHom, bilinearToMonoidHom_apply]
      simp [map_smul, LinearMap.smul_apply, smul_smul, sq, Units.val_mul]
  rw [hasPadicUnitsWeightAction_iff_mulAut]
  refine ⟨φ, fun α n ↦ ?_, fun α x ↦ ?_⟩
  · have hinl : ∀ z : Multiplicative N, β.groupExtension.inl z = β.inl z :=
      DFunLike.congr_fun (TauCeti.FactorSet.groupExtension_inl β)
    rw [hinl (ofAdd n), hinl]
    ext
    · change toAdd ((padicUnitsSmulAut (p := p)) (sqHom α) (β.inl (ofAdd n)).left) =
        toAdd (β.inl (ofAdd (((α ^ 2 : ℤ_[p]ˣ) : ℤ_[p]) • n))).left
      rw [TauCeti.FactorSet.inl_left, TauCeti.FactorSet.inl_left]
      rfl
    · change toAdd ((padicUnitsSmulAut (p := p)) α (β.inl (ofAdd n)).right) =
        toAdd (β.inl (ofAdd (((α ^ 2 : ℤ_[p]ˣ) : ℤ_[p]) • n))).right
      rw [TauCeti.FactorSet.inl_right, TauCeti.FactorSet.inl_right]
      simp [padicUnitsSmulAut]
  · rw [TauCeti.FactorSet.groupExtension_rightHom, TauCeti.FactorSet.rightHom_apply,
      TauCeti.FactorSet.rightHom_apply]
    rfl

/-- Any central extension satisfying `IsPadicAlternatingBilinearCocycle p` admits a
$\mathbb{Z}_p^\times$-weight action of weight $-2$ on $N$ and weight $-1$ on $H$. -/
theorem IsPadicAlternatingBilinearCocycle.hasPadicUnitsWeightAction
    {S : GroupExtension (Multiplicative N) E (Multiplicative H)}
    (hS : S.IsPadicAlternatingBilinearCocycle p) : S.HasPadicUnitsWeightAction p := by
  let _ := TauCeti.trivialMulDistribMulAction (Multiplicative H) (Multiplicative N)
  rcases hS with ⟨B, _, ⟨e⟩⟩
  exact (hasPadicUnitsWeightAction_bilinearFactorSet B).of_equiv e

end PadicLemmas

section ProfinitePadicFree

open scoped commutatorElement

private lemma central_commutator_padicPow {p : ℕ} [Fact p.Prime] {r : ℕ} {E : Type*} [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E]
    (hE : TauCeti.IsProP p E) (inl : Multiplicative (Fin r → ℤ_[p]) →* E) (hinl : Continuous inl)
    (x y : E) (ω : Fin r → ℤ_[p]) (hω : inl (ofAdd ω) = ⁅x, y⁆)
    (hc : ⁅x, y⁆ ∈ Subgroup.center E) (a b : ℤ_[p]) :
    hE.padicPow x a * hE.padicPow y b =
      inl (ofAdd ((a * b) • ω)) * hE.padicPow y b * hE.padicPow x a := by
  have hd : DenseRange (fun pq : ℕ × ℕ ↦ ((pq.1 : ℤ_[p]), (pq.2 : ℤ_[p]))) :=
    PadicInt.denseRange_natCast.prodMap PadicInt.denseRange_natCast
  have hcontL : Continuous (fun ab : ℤ_[p] × ℤ_[p] ↦ hE.padicPow x ab.1 * hE.padicPow y ab.2) :=
    (hE.continuous_padicPow.comp (continuous_fst.prodMk continuous_const)).mul
      (hE.continuous_padicPow.comp (continuous_snd.prodMk continuous_const))
  have hcontR : Continuous (fun ab : ℤ_[p] × ℤ_[p] ↦
      inl (ofAdd ((ab.1 * ab.2) • ω)) * hE.padicPow y ab.2 * hE.padicPow x ab.1) :=
    ((hinl.comp (continuous_ofAdd.comp ((continuous_fst.mul continuous_snd).smul
      continuous_const))).mul
      (hE.continuous_padicPow.comp (continuous_snd.prodMk continuous_const))).mul
      (hE.continuous_padicPow.comp (continuous_fst.prodMk continuous_const))
  refine congrFun (hd.equalizer hcontL hcontR (funext fun ⟨m, n⟩ ↦ ?_)) (a, b)
  simp only [Function.comp_apply, hE.padicPow_natCast]
  rw [central_commutator_pow hc m n, ← hω, ← map_pow, ← ofAdd_nsmul,
    ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_mul]

/-- **Unconditional $p$-adic Heisenberg structure**: let $p \neq 2$ be an odd prime and let
$S : 1 \to \mathbb{Z}_p^r \to E \to \mathbb{Z}_p^s \to 1$ be any central extension whose total group
$E$ is a compact totally disconnected topological group with continuous inclusion and projection.
Then $E$ is pro-$p$, $S$ satisfies `IsPadicAlternatingBilinearCocycle p`, and $S$ satisfies
`HasPadicUnitsWeightAction p`. -/
theorem isPadicAlternatingBilinearCocycle_of_profinite {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {r s : ℕ} {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [TotallyDisconnectedSpace E]
    (S : GroupExtension (Multiplicative (Fin r → ℤ_[p])) E (Multiplicative (Fin s → ℤ_[p])))
    (hcent : S.IsCentral) (hinl : Continuous S.inl) (hrh : Continuous S.rightHom) :
    TauCeti.IsProP p E ∧ S.IsPadicAlternatingBilinearCocycle p ∧
      S.HasPadicUnitsWeightAction p := by
  let _ := TauCeti.trivialMulDistribMulAction
    (Multiplicative (Fin s → ℤ_[p])) (Multiplicative (Fin r → ℤ_[p]))
  have hE : TauCeti.IsProP p E :=
    S.isProP hinl (MonoidHom.isOpenQuotientMap_of_isQuotientMap
      (Topology.IsQuotientMap.of_surjective_continuous S.rightHom_surjective hrh)).isOpenMap
      (TauCeti.isProP_multiplicative_pi_padicInt p (Fin r))
      (TauCeti.isProP_multiplicative_pi_padicInt p (Fin s))
  choose x hx using fun j : Fin s ↦ S.rightHom_surjective (ofAdd (Pi.single j (1 : ℤ_[p])))
  have hx_pow : ∀ (j : Fin s) (c : ℤ_[p]),
      S.rightHom (hE.padicPow (x j) c) = ofAdd (Pi.single j c) := fun j c ↦ by
    have hmap := hE.map_padicPow_pi (⟨S.rightHom, hrh⟩ : E →ₜ* Multiplicative (Fin s → ℤ_[p]))
      (x j) c
    change S.rightHom (hE.padicPow (x j) c) = ofAdd (c • toAdd (S.rightHom (x j))) at hmap
    rw [hx j, toAdd_ofAdd] at hmap
    exact hmap.trans (congrArg ofAdd (by ext i; simp [Pi.single_apply]))
  let σ : S.Section :=
    { toFun h := (List.ofFn fun j : Fin s ↦ hE.padicPow (x j) (toAdd h j)).prod
      rightInverse_rightHom h := by
        rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
        apply toAdd.injective; rw [toAdd_prod]; ext i; simp [hx_pow, Pi.single_apply] }
  have hσ1 : σ 1 = 1 := by
    change (List.ofFn fun j : Fin s ↦
      hE.padicPow (x j) (toAdd (1 : Multiplicative (Fin s → ℤ_[p])) j)).prod = 1; simp
  choose ω hω using fun j k : Fin s ↦ (fun ⟨w, hw⟩ ↦ (⟨toAdd w, by rwa [ofAdd_toAdd]⟩ :
    ∃ ω : Fin r → ℤ_[p], S.inl (ofAdd ω) = ⁅x j, x k⁆)) ((S.rightHom_eq_one_iff ⁅x j, x k⁆).mp
      (by rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]))
  let B_raw : (Fin s → ℤ_[p]) →ₗ[ℤ_[p]] (Fin s → ℤ_[p]) →ₗ[ℤ_[p]] (Fin r → ℤ_[p]) :=
    LinearMap.mk₂ ℤ_[p]
      (fun a b ↦ ∑ pq : Fin s × Fin s, if pq.2 < pq.1 then (a pq.1 * b pq.2) • ω pq.1 pq.2 else 0)
      (fun _ _ _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [add_mul, add_smul])
      (fun _ _ _ ↦ by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_assoc, mul_smul])
      (fun _ _ _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_add, add_smul])
      (fun c a b ↦ by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun pq _ ↦ by
          split_ifs <;> simp [mul_left_comm (a pq.1) c (b pq.2), mul_smul])
  have hfac : TauCeti.GroupExtension.factorSet σ hσ1 hcent.inducesAction_trivial =
      bilinearFactorSet (R := ℤ_[p]) B_raw := by
    refine TauCeti.FactorSet.ext fun ⟨h₁, h₂⟩ ↦ S.inl_injective ?_
    rw [TauCeti.GroupExtension.inl_factorSet]
    have hmul : (σ h₁ : E) * σ h₂ =
        S.inl (bilinearFactorSet (R := ℤ_[p]) B_raw (h₁, h₂)) * σ (h₁ * h₂) := by
      change (List.ofFn fun j : Fin s ↦ hE.padicPow (x j) (toAdd h₁ j)).prod *
          (List.ofFn fun j : Fin s ↦ hE.padicPow (x j) (toAdd h₂ j)).prod = _
      rw [orderedProd_mul_inl_gen S.inl hcent.inl_mem_center (fun j c ↦ hE.padicPow (x j) c)
        (fun j a b ↦ (hE.padicPow_add (x j) a b).symm)
        (fun j k a b ↦ ofAdd ((a * b) • ω j k))
        (fun j k a b _ ↦ central_commutator_padicPow hE S.inl hinl (x j) (x k) (ω j k)
          (hω j k) (hω j k ▸ hcent.inl_mem_center _) a b)]
      refine congrArg₂ (· * ·) (congrArg S.inl (toAdd.injective ?_)) rfl
      rw [toAdd_prod, bilinearFactorSet_apply, toAdd_ofAdd, LinearMap.mk₂_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hmul, mul_inv_cancel_right]
  have hequiv : Nonempty ((bilinearFactorSet (R := ℤ_[p]) B_raw).groupExtension.Equiv S) :=
    hfac ▸ ⟨TauCeti.GroupExtension.factorSetToGroupExtensionEquiv σ hσ1 hcent.inducesAction_trivial⟩
  rcases hequiv with ⟨e₀⟩
  have hpadic : S.IsPadicAlternatingBilinearCocycle p :=
    e₀.isPadicAlternatingBilinearCocycle_iff.mp
      (isPadicAlternatingBilinearCocycle_bilinearFactorSet hp B_raw)
  exact ⟨hE, hpadic, hpadic.hasPadicUnitsWeightAction⟩

/-- Free-module coordinate transport for `isPadicAlternatingBilinearCocycle_of_profinite` along
$\mathbb{Z}_p$-linear equivalences $N \simeq_{\mathbb{Z}_p} \mathbb{Z}_p^r$ and
$H \simeq_{\mathbb{Z}_p} \mathbb{Z}_p^s$. -/
theorem isPadicAlternatingBilinearCocycle_of_profinite_equiv {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {r s : ℕ} {N E H : Type*} [AddCommGroup N] [Module ℤ_[p] N]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [TotallyDisconnectedSpace E] [AddCommGroup H] [Module ℤ_[p] H]
    (eN : N ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p])) (eH : H ≃ₗ[ℤ_[p]] (Fin s → ℤ_[p]))
    (S : GroupExtension (Multiplicative N) E (Multiplicative H)) (hcent : S.IsCentral)
    (hinl : Continuous (S.inl.comp eN.symm.toAddEquiv.toMultiplicative.toMonoidHom))
    (hrh : Continuous (eH.toAddEquiv.toMultiplicative.toMonoidHom.comp S.rightHom)) :
    TauCeti.IsProP p E ∧ S.IsPadicAlternatingBilinearCocycle p ∧
      S.HasPadicUnitsWeightAction p := by
  let _ := TauCeti.trivialMulDistribMulAction (Multiplicative H) (Multiplicative N)
  let _ := TauCeti.trivialMulDistribMulAction
    (Multiplicative (Fin s → ℤ_[p])) (Multiplicative (Fin r → ℤ_[p]))
  let S' := S.relabel eN.symm.toAddEquiv.toMultiplicative eH.toAddEquiv.toMultiplicative
  have hcent' : S'.IsCentral := (isCentral_iff S').mpr fun _ hx ↦ by
    rcases MonoidHom.mem_range.mp hx with ⟨v, rfl⟩
    rw [relabel_inl, MonoidHom.comp_apply]; exact hcent.inl_mem_center _
  obtain ⟨hE, ⟨B', hB', ⟨eqv⟩⟩, _⟩ := isPadicAlternatingBilinearCocycle_of_profinite hp S' hcent'
    (by rwa [relabel_inl]) (by rwa [relabel_rightHom])
  let B : H →ₗ[ℤ_[p]] H →ₗ[ℤ_[p]] N :=
    { toFun h₁ := eN.symm.toLinearMap.comp ((B' (eH h₁)).comp eH.toLinearMap)
      map_add' _ _ := by ext; simp, map_smul' _ _ := by ext; simp }
  let β := bilinearFactorSet (R := ℤ_[p]) B; let β' := bilinearFactorSet (R := ℤ_[p]) B'
  let tr : β.Extension ≃* β'.Extension :=
    { toFun x := ⟨ofAdd (eN (toAdd x.left)), ofAdd (eH (toAdd x.right))⟩
      invFun y := ⟨ofAdd (eN.symm (toAdd y.left)), ofAdd (eH.symm (toAdd y.right))⟩
      left_inv x := by ext <;> simp, right_inv y := by ext <;> simp
      map_mul' _ _ := by ext <;> simp [β, β', B] }
  let φS : β.Extension →* E := eqv.toMulEquiv.toMonoidHom.comp tr.toMonoidHom
  have hcomp_inl : φS.comp β.groupExtension.inl = S.inl := MonoidHom.ext fun n ↦ by
    change eqv (tr (β.groupExtension.inl n)) = S.inl n
    rw [show tr (β.groupExtension.inl n) = β'.groupExtension.inl (ofAdd (eN (toAdd n))) from by
      rw [TauCeti.FactorSet.groupExtension_inl, TauCeti.FactorSet.groupExtension_inl]
      ext <;> simp [tr], eqv.map_inl, relabel_inl, MonoidHom.comp_apply]
    simp [AddEquiv.toMultiplicative]
  have hrh_comp : S.rightHom.comp φS = β.groupExtension.rightHom := MonoidHom.ext fun x ↦ by
    have hrh' := eqv.rightHom_map (tr x)
    rw [relabel_rightHom, MonoidHom.comp_apply, TauCeti.FactorSet.groupExtension_rightHom,
      TauCeti.FactorSet.rightHom_apply] at hrh'
    change S.rightHom (eqv (tr x)) = β.groupExtension.rightHom x
    rw [TauCeti.FactorSet.groupExtension_rightHom, TauCeti.FactorSet.rightHom_apply]
    exact eH.toAddEquiv.toMultiplicative.injective
      (by simpa [tr, AddEquiv.toMultiplicative] using hrh')
  have hpadic : S.IsPadicAlternatingBilinearCocycle p :=
    ⟨B, fun h ↦ by simp [B, hB' (eH h)], ⟨Equiv.ofMonoidHom φS hcomp_inl hrh_comp⟩⟩
  exact ⟨hE, hpadic, hpadic.hasPadicUnitsWeightAction⟩

end ProfinitePadicFree

section ModPReduction

section Equivalence

variable {p : ℕ} [Fact p.Prime] {H : Type*} [AddCommGroup H] [Module ℤ_[p] H]
  {Hbar Nbar : Type*} [CommGroup Hbar] [CommGroup Nbar]

/-- A bimultiplicative map valued in a $p$-torsion group $\bar{N}$ is invariant under congruence
modulo $p \cdot H$. -/
theorem modP_bilinear_congr (hNbar : ∀ y : Nbar, y ^ p = 1) (qH : Multiplicative H →* Hbar)
    (hqH_ker : ∀ h : Multiplicative H, h ∈ qH.ker ↔ ∃ k : H, ofAdd ((p : ℤ_[p]) • k) = h)
    (F : Multiplicative H →* Multiplicative H →* Nbar) {x₁ x₂ y₁ y₂ : Multiplicative H}
    (hx : qH x₁ = qH x₂) (hy : qH y₁ = qH y₂) : F x₁ y₁ = F x₂ y₂ := by
  rcases (hqH_ker _).mp (by rw [MonoidHom.mem_ker, map_mul, map_inv, hx, mul_inv_cancel] :
    x₁ * x₂⁻¹ ∈ qH.ker) with ⟨kx, hkx_eq⟩
  rcases (hqH_ker _).mp (by rw [MonoidHom.mem_ker, map_mul, map_inv, hy, mul_inv_cancel] :
    y₁ * y₂⁻¹ ∈ qH.ker) with ⟨ky, hky_eq⟩
  have hx_eq : x₁ = (ofAdd kx) ^ p * x₂ := eq_mul_of_mul_inv_eq <| by
    rw [← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], hkx_eq]
  have hy_eq : y₁ = (ofAdd ky) ^ p * y₂ := eq_mul_of_mul_inv_eq <| by
    rw [← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], hky_eq]
  rw [hx_eq, hy_eq, map_mul (F _), map_pow (F _), hNbar, one_mul, map_mul F, MonoidHom.mul_apply,
    map_pow F, MonoidHom.pow_apply, hNbar, one_mul]

/-- **Mod-$p$ exterior comparison**: given a surjective group homomorphism
$q_H : \mathrm{Multiplicative}(H) \twoheadrightarrow \bar{H}$ with kernel
$\{h \mid \exists k \in H,\, \mathrm{ofAdd}(p \cdot k) = h\}$ and a commutative group $\bar{N}$ of
exponent dividing $p$, pullback along $q_H$ establishes a bijection between alternating
bimultiplicative maps $\bar{H} \to* \bar{H} \to* \bar{N}$ and alternating bimultiplicative maps
$\mathrm{Multiplicative}(H) \to* \mathrm{Multiplicative}(H) \to* \bar{N}$. -/
noncomputable def altBilinearModPEquiv (hNbar : ∀ y : Nbar, y ^ p = 1)
    (qH : Multiplicative H →* Hbar) (hqH_surj : Function.Surjective qH)
    (hqH_ker : ∀ h : Multiplicative H, h ∈ qH.ker ↔ ∃ k : H, ofAdd ((p : ℤ_[p]) • k) = h) :
    {B : Hbar →* Hbar →* Nbar // IsAlternatingBilinearMap B} ≃
      {F : Multiplicative H →* Multiplicative H →* Nbar // IsAlternatingBilinearMap F} where
  toFun B := ⟨pullbackBilinearMap B.1 qH, B.2.pullback qH⟩
  invFun F :=
    let s := Function.surjInv hqH_surj
    have hs : ∀ u : Hbar, qH (s u) = u := Function.surjInv_eq hqH_surj
    ⟨{ toFun u :=
         { toFun v := F.1 (s u) (s v)
           map_one' := (modP_bilinear_congr hNbar qH hqH_ker F.1 rfl
             ((hs 1).trans (map_one qH).symm)).trans (map_one (F.1 (s u)))
           map_mul' v₁ v₂ :=
             (modP_bilinear_congr hNbar qH hqH_ker F.1 (x₂ := s u) (y₂ := s v₁ * s v₂) rfl
               (by rw [hs, map_mul, hs, hs])).trans (map_mul (F.1 (s u)) _ _) }
       map_one' := MonoidHom.ext fun v ↦ (modP_bilinear_congr hNbar qH hqH_ker F.1 (x₂ := 1)
         ((hs 1).trans (map_one qH).symm) rfl).trans (by simp)
       map_mul' u₁ u₂ := MonoidHom.ext fun v ↦ (modP_bilinear_congr hNbar qH hqH_ker F.1
         (x₂ := s u₁ * s u₂) (by rw [hs, map_mul, hs, hs]) rfl).trans
         (by rw [map_mul F.1, MonoidHom.mul_apply]; rfl) },
     fun u ↦ F.2 (s u)⟩
  left_inv B := Subtype.ext <| MonoidHom.ext fun u ↦ MonoidHom.ext fun v ↦ by
    change B.1 (qH (Function.surjInv hqH_surj u)) (qH (Function.surjInv hqH_surj v)) = B.1 u v
    rw [Function.surjInv_eq hqH_surj, Function.surjInv_eq hqH_surj]
  right_inv F := Subtype.ext <| MonoidHom.ext fun x ↦ MonoidHom.ext fun y ↦
    modP_bilinear_congr hNbar qH hqH_ker F.1
      (Function.surjInv_eq hqH_surj (qH x)) (Function.surjInv_eq hqH_surj (qH y))

@[simp, grind =]
lemma altBilinearModPEquiv_apply_coe (hNbar : ∀ y : Nbar, y ^ p = 1)
    (qH : Multiplicative H →* Hbar) (hqH_surj : Function.Surjective qH)
    (hqH_ker : ∀ h : Multiplicative H, h ∈ qH.ker ↔ ∃ k : H, ofAdd ((p : ℤ_[p]) • k) = h)
    (B : {B : Hbar →* Hbar →* Nbar // IsAlternatingBilinearMap B}) :
    (altBilinearModPEquiv hNbar qH hqH_surj hqH_ker B).1 = pullbackBilinearMap B.1 qH := rfl

end Equivalence

section ReductionPredicate

variable {N E H Nbar Ebar Hbar : Type*}
  [CommGroup N] [Group E] [CommGroup H] [CommGroup Nbar] [Group Ebar] [CommGroup Hbar]

/-- A *mod-$p$ Heisenberg reduction* of a central extension $S : 1 \to N \to E \to H \to 1$
relative to homomorphisms $q_N : N \to* \bar{N}$ and $q_H : H \to* \bar{H}$ consists of an
extension $\bar{S} : 1 \to \bar{N} \to \bar{E} \to \bar{H} \to 1$ satisfying
`IsAlternatingBilinearCocycle` together with a homomorphism $\varphi_E : E \to* \bar{E}$
intertwining $(q_N, q_H)$. -/
def IsModPHeisenbergReduction (qN : N →* Nbar) (qH : H →* Hbar)
    (S : GroupExtension N E H) (Sbar : GroupExtension Nbar Ebar Hbar) (φE : E →* Ebar) : Prop :=
  Sbar.IsAlternatingBilinearCocycle ∧ φE.comp S.inl = Sbar.inl.comp qN ∧
    Sbar.rightHom.comp φE = qH.comp S.rightHom

lemma isModPHeisenbergReduction_def (qN : N →* Nbar) (qH : H →* Hbar)
    (S : GroupExtension N E H) (Sbar : GroupExtension Nbar Ebar Hbar) (φE : E →* Ebar) :
    IsModPHeisenbergReduction qN qH S Sbar φE =
      (Sbar.IsAlternatingBilinearCocycle ∧ φE.comp S.inl = Sbar.inl.comp qN ∧
        Sbar.rightHom.comp φE = qH.comp S.rightHom) := rfl

@[grind =]
lemma isModPHeisenbergReduction_iff {qN : N →* Nbar} {qH : H →* Hbar}
    {S : GroupExtension N E H} {Sbar : GroupExtension Nbar Ebar Hbar} {φE : E →* Ebar} :
    IsModPHeisenbergReduction qN qH S Sbar φE ↔
      Sbar.IsAlternatingBilinearCocycle ∧ φE.comp S.inl = Sbar.inl.comp qN ∧
        Sbar.rightHom.comp φE = qH.comp S.rightHom := Iff.rfl

/-- Transporting a mod-$p$ Heisenberg reduction along an equivalence $S_1 \simeq S_2$ of the
source extension. -/
theorem IsModPHeisenbergReduction.of_equiv_source {E₂ : Type*} [Group E₂]
    {qN : N →* Nbar} {qH : H →* Hbar} {S₁ : GroupExtension N E H} {S₂ : GroupExtension N E₂ H}
    {Sbar : GroupExtension Nbar Ebar Hbar} {φ₁ : E →* Ebar}
    (hred : IsModPHeisenbergReduction qN qH S₁ Sbar φ₁) (e : S₁.Equiv S₂) :
    IsModPHeisenbergReduction qN qH S₂ Sbar (φ₁.comp e.symm.toMonoidHom) := by
  refine ⟨hred.1, MonoidHom.ext fun n ↦ ?_, MonoidHom.ext fun x ↦ ?_⟩
  · change φ₁ (e.symm (S₂.inl n)) = Sbar.inl (qN n)
    rw [e.symm.map_inl]; exact DFunLike.congr_fun hred.2.1 n
  · change Sbar.rightHom (φ₁ (e.symm x)) = qH (S₂.rightHom x)
    rw [← e.symm.rightHom_map x]; exact DFunLike.congr_fun hred.2.2 (e.symm x)

/-- Any mod-$p$ Heisenberg reduction morphism $\varphi_E : E \to* \bar{E}$ is surjective whenever
$q_N$ and $q_H$ are surjective. -/
theorem IsModPHeisenbergReduction.surjective {qN : N →* Nbar} {qH : H →* Hbar}
    (hqN : Function.Surjective qN) (hqH : Function.Surjective qH) {S : GroupExtension N E H}
    {Sbar : GroupExtension Nbar Ebar Hbar} {φE : E →* Ebar}
    (hred : IsModPHeisenbergReduction qN qH S Sbar φE) : Function.Surjective φE := fun ybar ↦ by
  obtain ⟨h, hh⟩ := hqH (Sbar.rightHom ybar)
  obtain ⟨e, rfl⟩ := S.rightHom_surjective h
  obtain ⟨nbar, hnbar⟩ := (Sbar.rightHom_eq_iff _ _).mp
    (by simpa [MonoidHom.comp_apply, hh] using (DFunLike.congr_fun hred.2.2 e).symm)
  obtain ⟨n, rfl⟩ := hqN nbar
  refine ⟨S.inl n * e, ?_⟩
  have hinl := DFunLike.congr_fun hred.2.1 n
  simp only [MonoidHom.comp_apply] at hinl; rw [map_mul, hinl, hnbar]

end ReductionPredicate

/-- **Existence of mod-$p$ Heisenberg reductions**: if $S$ satisfies `IsAlternatingBilinearCocycle`
(in particular if $S$ satisfies `IsPadicAlternatingBilinearCocycle p`), then $S$ admits a mod-$p$
Heisenberg reduction `(Sbar, φE)` relative to $(q_N, q_H)$. -/
theorem exists_isModPHeisenbergReduction.{uN, uE, uH, uNbar, uHbar} {p : ℕ} [Fact p.Prime]
    {N : Type uN} {E : Type uE} {H : Type uH}
    [AddCommGroup N] [Group E] [AddCommGroup H] [Module ℤ_[p] H]
    {Nbar : Type uNbar} {Hbar : Type uHbar} [CommGroup Nbar] [CommGroup Hbar]
    (hNbar : ∀ y : Nbar, y ^ p = 1) (qN : Multiplicative N →* Nbar)
    (qH : Multiplicative H →* Hbar) (hqH_surj : Function.Surjective qH)
    (hqH_ker : ∀ h : Multiplicative H, h ∈ qH.ker ↔ ∃ k : H, ofAdd ((p : ℤ_[p]) • k) = h)
    {S : GroupExtension (Multiplicative N) E (Multiplicative H)}
    (hS : S.IsAlternatingBilinearCocycle) :
    ∃ (Ebar : Type (max uHbar uNbar)) (_ : Group Ebar) (Sbar : GroupExtension Nbar Ebar Hbar)
      (φE : E →* Ebar), IsModPHeisenbergReduction qN qH S Sbar φE := by
  let _ := TauCeti.trivialMulDistribMulAction (Multiplicative H) (Multiplicative N)
  let _ := TauCeti.trivialMulDistribMulAction Hbar Nbar
  rcases hS with ⟨B, hB, ⟨e⟩⟩
  let F : {F : Multiplicative H →* Multiplicative H →* Nbar // IsAlternatingBilinearMap F} :=
    ⟨pushoutBilinearMap B qN, hB.pushout qN⟩
  let Bbar := (altBilinearModPEquiv hNbar qH hqH_surj hqH_ker).symm F
  have hBbar_pull : pullbackBilinearMap Bbar.1 qH = F.1 :=
    congrArg Subtype.val ((altBilinearModPEquiv hNbar qH hqH_surj hqH_ker).apply_symm_apply F)
  let β := TauCeti.FactorSet.ofBimultiplicative B TauCeti.trivialMulDistribMulAction_smul
  let βbar := TauCeti.FactorSet.ofBimultiplicative Bbar.1 TauCeti.trivialMulDistribMulAction_smul
  let ψ : β.Extension →* βbar.Extension :=
    { toFun x := ⟨qN x.left, qH x.right⟩, map_one' := by ext <;> simp,
      map_mul' x y := by
        ext
        · simp only [TauCeti.FactorSet.Extension.mul_left,
            TauCeti.trivialMulDistribMulAction_smul, β, βbar,
            TauCeti.FactorSet.ofBimultiplicative_apply, map_mul]
          have hxy := DFunLike.congr_fun (DFunLike.congr_fun hBbar_pull x.right) y.right
          simp only [pullbackBilinearMap_apply, F, pushoutBilinearMap_apply] at hxy; rw [hxy]
        · simp }
  refine ⟨βbar.Extension, inferInstance, βbar.groupExtension, ψ.comp e.symm.toMonoidHom,
    ⟨Bbar.1, Bbar.2, ⟨Equiv.refl _⟩⟩, MonoidHom.ext fun n ↦ ?_, MonoidHom.ext fun x ↦ ?_⟩
  · change ψ (e.symm (S.inl n)) = βbar.groupExtension.inl (qN n)
    rw [e.symm.map_inl, TauCeti.FactorSet.groupExtension_inl, TauCeti.FactorSet.groupExtension_inl]
    ext <;> simp [ψ]
  · have hrh : β.groupExtension.rightHom (e.symm x) = S.rightHom x := e.symm.rightHom_map x
    rw [TauCeti.FactorSet.groupExtension_rightHom, TauCeti.FactorSet.rightHom_apply] at hrh
    change βbar.groupExtension.rightHom (ψ (e.symm x)) = qH (S.rightHom x)
    rw [TauCeti.FactorSet.groupExtension_rightHom, TauCeti.FactorSet.rightHom_apply]
    simp [ψ, hrh]

section ReductionUniqueness

attribute [local instance] TauCeti.trivialMulDistribMulAction

private lemma modP_reduction_factorSet_rel {N E H Nbar Ebar Hbar : Type*}
    [CommGroup N] [Group E] [CommGroup H] [CommGroup Nbar] [Group Ebar] [CommGroup Hbar]
    (qN : N →* Nbar) (qH : H →* Hbar) (S : GroupExtension N E H) (hScent : S.IsCentral)
    (σ : S.Section) (hσ1 : σ 1 = 1)
    {Sbar : GroupExtension Nbar Ebar Hbar} (B : Hbar →* Hbar →* Nbar)
    (e : (TauCeti.FactorSet.ofBimultiplicative B
      TauCeti.trivialMulDistribMulAction_smul).groupExtension.Equiv Sbar)
    (φ : E →* Ebar) (hinl : φ.comp S.inl = Sbar.inl.comp qN)
    (hrh : Sbar.rightHom.comp φ = qH.comp S.rightHom) (h₁ h₂ : H) :
    (e.symm (φ (σ h₁))).left * (e.symm (φ (σ h₂))).left * B (qH h₁) (qH h₂) =
      qN (TauCeti.GroupExtension.factorSet σ hσ1 hScent.inducesAction_trivial (h₁, h₂)) *
        (e.symm (φ (σ (h₁ * h₂)))).left := by
  let ψ : E →* _ := e.symm.toMonoidHom.comp φ
  have hψ_inl : ∀ n : N, ψ (S.inl n) = (TauCeti.FactorSet.ofBimultiplicative B
      TauCeti.trivialMulDistribMulAction_smul).inl (qN n) := fun n ↦ by
    have hc := DFunLike.congr_fun hinl n; simp only [MonoidHom.comp_apply] at hc
    change e.symm (φ (S.inl n)) = _
    rw [hc, ← TauCeti.FactorSet.groupExtension_inl]; exact e.symm.map_inl (qN n)
  have hψ_right : ∀ h : H, (ψ (σ h)).right = qH h := fun h ↦ by
    have hr := e.symm.rightHom_map (φ (σ h))
    rw [TauCeti.FactorSet.groupExtension_rightHom, TauCeti.FactorSet.rightHom_apply] at hr
    have hc := DFunLike.congr_fun hrh (σ h)
    simp only [MonoidHom.comp_apply, Section.rightHom_section] at hc; exact hr.trans hc
  have hsec : (σ h₁ : E) * σ h₂ = S.inl
      (TauCeti.GroupExtension.factorSet σ hσ1 hScent.inducesAction_trivial (h₁, h₂)) *
      σ (h₁ * h₂) := by rw [TauCeti.GroupExtension.inl_factorSet, inv_mul_cancel_right]
  have hmap := congrArg (fun z ↦ z.left) (congrArg ψ hsec)
  simp only [map_mul, TauCeti.FactorSet.Extension.mul_left,
    TauCeti.trivialMulDistribMulAction_smul, TauCeti.FactorSet.ofBimultiplicative_apply,
    hψ_right, hψ_inl, TauCeti.FactorSet.inl_left, TauCeti.FactorSet.inl_right, map_one B,
    MonoidHom.one_apply, mul_one] at hmap
  exact hmap

/-- **Uniqueness of mod-$p$ Heisenberg reductions**: for an odd prime $p \neq 2$, if
$q_H : H \twoheadrightarrow \bar{H}$ is surjective, $\bar{N}$ has exponent dividing $p$, and
$(\bar{S}_1, \varphi_1)$ and $(\bar{S}_2, \varphi_2)$ are any two mod-$p$ Heisenberg reductions of
the same central extension $S$ relative to $(q_N, q_H)$, then $\bar{S}_1$ and $\bar{S}_2$ are
equivalent as extensions of $\bar{H}$ by $\bar{N}$. -/
theorem IsModPHeisenbergReduction.nonempty_equiv {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {N E H Nbar Ebar₁ Ebar₂ Hbar : Type*} [CommGroup N] [Group E] [CommGroup H]
    [CommGroup Nbar] [Group Ebar₁] [Group Ebar₂] [CommGroup Hbar]
    {qN : N →* Nbar} {qH : H →* Hbar} (hqH : Function.Surjective qH)
    (hNbar : ∀ y : Nbar, y ^ p = 1) {S : GroupExtension N E H} (hScent : S.IsCentral)
    {Sbar₁ : GroupExtension Nbar Ebar₁ Hbar} {φ₁ : E →* Ebar₁}
    {Sbar₂ : GroupExtension Nbar Ebar₂ Hbar} {φ₂ : E →* Ebar₂}
    (hred₁ : IsModPHeisenbergReduction qN qH S Sbar₁ φ₁)
    (hred₂ : IsModPHeisenbergReduction qN qH S Sbar₂ φ₂) : Nonempty (Sbar₁.Equiv Sbar₂) := by
  rcases hred₁ with ⟨⟨B₁, hB₁, ⟨e₁⟩⟩, hinl₁, hrh₁⟩
  rcases hred₂ with ⟨⟨B₂, hB₂, ⟨e₂⟩⟩, hinl₂, hrh₂⟩
  suffices hB_eq : B₁ = B₂ by subst hB_eq; exact ⟨e₁.symm.trans e₂⟩
  let σ : S.Section := TauCeti.GroupExtension.normalizeSection S.surjInvRightHom
  have hσ1 : σ 1 = 1 := TauCeti.GroupExtension.normalizeSection_one _
  let α := TauCeti.GroupExtension.factorSet σ hσ1 hScent.inducesAction_trivial
  let c_diff : H → H → Additive Nbar := fun x y ↦
    Additive.ofMul (B₁ (qH x) (qH y) / B₂ (qH x) (qH y))
  have hc_cob : groupCohomology.IsCoboundary c_diff := by
    rw [groupCohomology.isCoboundary_iff]
    refine ⟨fun x ↦ Additive.ofMul ((e₁.symm (φ₁ (σ x))).left / (e₂.symm (φ₂ (σ x))).left), ?_⟩
    rw [groupCohomology.coboundary_eq_iff]; intro x y
    have h1 := congrArg Additive.ofMul
      (modP_reduction_factorSet_rel qN qH S hScent σ hσ1 B₁ e₁ φ₁ hinl₁ hrh₁ x y)
    have h2 := congrArg Additive.ofMul
      (modP_reduction_factorSet_rel qN qH S hScent σ hσ1 B₂ e₂ φ₂ hinl₂ hrh₂ x y)
    simp only [c_diff, ofMul_mul, ofMul_div] at h1 h2 ⊢
    have hdiff := sub_eq_zero.mpr (congrArg₂ (· - ·) h1 h2).symm
    apply eq_of_sub_eq_zero
    exact (by abel : _ =
      (Additive.ofMul (qN (α (x, y))) + Additive.ofMul (e₁.symm (φ₁ (σ (x * y)))).left -
        (Additive.ofMul (qN (α (x, y))) + Additive.ofMul (e₂.symm (φ₂ (σ (x * y)))).left)) -
      (Additive.ofMul (e₁.symm (φ₁ (σ x))).left + Additive.ofMul (e₁.symm (φ₁ (σ y))).left +
          Additive.ofMul (B₁ (qH x) (qH y)) -
        (Additive.ofMul (e₂.symm (φ₂ (σ x))).left + Additive.ofMul (e₂.symm (φ₂ (σ y))).left +
          Additive.ofMul (B₂ (qH x) (qH y))))).trans hdiff
  ext u v; obtain ⟨x, rfl⟩ := hqH u; obtain ⟨y, rfl⟩ := hqH v
  have hanti := groupCohomology.antisymCup_eq_zero_of_isCoboundary hc_cob (mul_comm x y)
  simp only [groupCohomology.antisymCup_apply, c_diff, hB₁.map_swap (qH x) (qH y),
    hB₂.map_swap (qH x) (qH y), ofMul_div, ofMul_inv] at hanti
  set d := B₁ (qH x) (qH y) / B₂ (qH x) (qH y)
  have hd2 : d ^ 2 = 1 := Additive.ofMul.injective <|
    (by rw [sq, ofMul_mul, show d = B₁ (qH x) (qH y) / B₂ (qH x) (qH y) from rfl, ofMul_div,
      ← hanti]; abel : Additive.ofMul (d ^ 2) = 0).trans ofMul_one.symm
  have hd1 : orderOf d ∣ 1 :=
    ((Nat.coprime_primes Nat.prime_two Fact.out).mpr hp.symm).gcd_eq_one ▸
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hd2) (orderOf_dvd_of_pow_eq_one (hNbar d))
  exact div_eq_one.mp (by simpa only [pow_one] using orderOf_dvd_iff_pow_eq_one.mp hd1)

end ReductionUniqueness

/-- Equality of extension classes in `ExtClass Hbar Nbar` for any two mod-$p$ Heisenberg reductions
of the same central extension ($p \neq 2$). -/
theorem IsModPHeisenbergReduction.extClass_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {N E H : Type*} {Nbar Ebar₁ Ebar₂ Hbar : Type}
    [CommGroup N] [Group E] [CommGroup H]
    [CommGroup Nbar] [Group Ebar₁] [Group Ebar₂] [CommGroup Hbar] [MulDistribMulAction Hbar Nbar]
    {qN : N →* Nbar} {qH : H →* Hbar} (hqH : Function.Surjective qH)
    (hNbar : ∀ y : Nbar, y ^ p = 1) {S : GroupExtension N E H} (hScent : S.IsCentral)
    {Sbar₁ : GroupExtension Nbar Ebar₁ Hbar} {φ₁ : E →* Ebar₁}
    {Sbar₂ : GroupExtension Nbar Ebar₂ Hbar} {φ₂ : E →* Ebar₂}
    (hred₁ : IsModPHeisenbergReduction qN qH S Sbar₁ φ₁)
    (hred₂ : IsModPHeisenbergReduction qN qH S Sbar₂ φ₂)
    (hact₁ : TauCeti.GroupExtension.InducesAction Sbar₁)
    (hact₂ : TauCeti.GroupExtension.InducesAction Sbar₂) :
    ExtClass.mk Sbar₁ hact₁ = ExtClass.mk Sbar₂ hact₂ :=
  (ExtClass.mk_eq_mk_iff _ _ hact₁ hact₂).mpr (hred₁.nonempty_equiv hp hqH hNbar hScent hred₂)

/-- Coordinatewise reduction modulo $p$ as a multiplicative group homomorphism
`Multiplicative (Fin d → ℤ_[p]) →* Multiplicative (Fin d → ZMod p)`. -/
noncomputable def piPadicToZModHom (p : ℕ) [Fact p.Prime] (d : ℕ) :
    Multiplicative (Fin d → ℤ_[p]) →* Multiplicative (Fin d → ZMod p) where
  toFun v := ofAdd fun i ↦ PadicInt.toZMod (toAdd v i)
  map_one' := by apply toAdd.injective; ext i; simp
  map_mul' _ _ := by apply toAdd.injective; ext i; simp

@[simp, grind =]
lemma toAdd_piPadicToZModHom_apply (p : ℕ) [Fact p.Prime] (d : ℕ)
    (v : Multiplicative (Fin d → ℤ_[p])) (i : Fin d) :
    toAdd (piPadicToZModHom p d v) i = PadicInt.toZMod (toAdd v i) := rfl

/-- Coordinatewise reduction `piPadicToZModHom p d` is surjective. -/
theorem piPadicToZModHom_surjective (p : ℕ) [Fact p.Prime] (d : ℕ) :
    Function.Surjective (piPadicToZModHom p d) := fun w ↦ by
  choose u hu using fun i : Fin d ↦ ZMod.ringHom_surjective PadicInt.toZMod (toAdd w i)
  exact ⟨ofAdd u, toAdd.injective (funext hu)⟩

/-- The kernel of `piPadicToZModHom p d` is $p \cdot \mathbb{Z}_p^d$. -/
theorem mem_ker_piPadicToZModHom_iff (p : ℕ) [Fact p.Prime] (d : ℕ)
    (v : Multiplicative (Fin d → ℤ_[p])) :
    v ∈ (piPadicToZModHom p d).ker ↔ ∃ k : Fin d → ℤ_[p], ofAdd ((p : ℤ_[p]) • k) = v := by
  rw [MonoidHom.mem_ker]; refine ⟨fun hv ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · choose k hk using fun i : Fin d ↦
      (PadicInt.toZMod_eq_zero_iff_dvd _).mp (congrFun (congrArg toAdd hv) i)
    exact ⟨k, toAdd.injective (funext fun i ↦ (hk i).symm)⟩
  · subst hk; apply toAdd.injective; ext i; simp [Pi.smul_apply, smul_eq_mul]

/-- **Existence and uniqueness of mod-$p$ Heisenberg reductions for profinite central extensions of
finite-rank free $\mathbb{Z}_p$-modules**: for an odd prime $p \neq 2$, every profinite central
extension $S : 1 \to \mathbb{Z}_p^r \to E \to \mathbb{Z}_p^s \to 1$ admits a surjective mod-$p$
Heisenberg reduction relative to `piPadicToZModHom`, unique up to equivalence of extensions. -/
theorem exists_isModPHeisenbergReduction_of_profinite {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {r s : ℕ} {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [TotallyDisconnectedSpace E]
    (S : GroupExtension (Multiplicative (Fin r → ℤ_[p])) E (Multiplicative (Fin s → ℤ_[p])))
    (hcent : S.IsCentral) (hinl : Continuous S.inl) (hrh : Continuous S.rightHom) :
    (∃ (Ebar : Type) (_ : Group Ebar)
        (Sbar : GroupExtension (Multiplicative (Fin r → ZMod p)) Ebar
          (Multiplicative (Fin s → ZMod p))) (φE : E →* Ebar),
      IsModPHeisenbergReduction (piPadicToZModHom p r) (piPadicToZModHom p s) S Sbar φE ∧
        Function.Surjective φE) ∧
    (∀ {Ebar₁ Ebar₂ : Type*} [Group Ebar₁] [Group Ebar₂]
        {Sbar₁ : GroupExtension (Multiplicative (Fin r → ZMod p)) Ebar₁
          (Multiplicative (Fin s → ZMod p))} {φ₁ : E →* Ebar₁}
        {Sbar₂ : GroupExtension (Multiplicative (Fin r → ZMod p)) Ebar₂
          (Multiplicative (Fin s → ZMod p))} {φ₂ : E →* Ebar₂},
      IsModPHeisenbergReduction (piPadicToZModHom p r) (piPadicToZModHom p s) S Sbar₁ φ₁ →
      IsModPHeisenbergReduction (piPadicToZModHom p r) (piPadicToZModHom p s) S Sbar₂ φ₂ →
      Nonempty (Sbar₁.Equiv Sbar₂)) := by
  have hNbar : ∀ y : Multiplicative (Fin r → ZMod p), y ^ p = 1 := fun y ↦
    (Subgroup.isElemAbelian_top_multiplicative p (Fin r → ZMod p)).pow_eq_one (Subgroup.mem_top y)
  obtain ⟨_, hpadic, _⟩ := isPadicAlternatingBilinearCocycle_of_profinite hp S hcent hinl hrh
  refine ⟨?_, fun hred₁ hred₂ ↦
    hred₁.nonempty_equiv hp (piPadicToZModHom_surjective p s) hNbar hcent hred₂⟩
  obtain ⟨Ebar, instG, Sbar, φE, hred⟩ := exists_isModPHeisenbergReduction hNbar
    (piPadicToZModHom p r) (piPadicToZModHom p s) (piPadicToZModHom_surjective p s)
    (mem_ker_piPadicToZModHom_iff p s) hpadic.isAlternatingBilinearCocycle
  exact ⟨Ebar, instG, Sbar, φE, hred,
    hred.surjective (piPadicToZModHom_surjective p r) (piPadicToZModHom_surjective p s)⟩

end ModPReduction

section PadicWitnesses

/-- The canonical $R$-bilinear map $((x_1, y_1), (x_2, y_2)) \mapsto x_1 y_2$ defining the
multiplication cocycle of `TauCeti.HeisenbergGroup R`. -/
def heisenbergBilinearMap (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun u v ↦ u.1 * v.2)
    (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ mul_left_comm _ _ _)

@[simp, grind =]
lemma heisenbergBilinearMap_apply {R : Type*} [CommRing R] (u v : R × R) :
    heisenbergBilinearMap R u v = u.1 * v.2 := rfl

attribute [local instance] TauCeti.trivialMulDistribMulAction in
/-- Explicit equivalence between `(bilinearFactorSet (heisenbergBilinearMap R)).groupExtension` and
`heisenbergCentralExtension R` for any commutative ring $R$. -/
noncomputable def bilinearFactorSetHeisenbergEquiv (R : Type*) [CommRing R] :
    (bilinearFactorSet (R := R) (heisenbergBilinearMap R)).groupExtension.Equiv
      (heisenbergCentralExtension R) := by
  let β := bilinearFactorSet (R := R) (heisenbergBilinearMap R)
  let φ : β.Extension →* TauCeti.HeisenbergGroup R :=
    { toFun a := ⟨(toAdd a.right).1, (toAdd a.right).2, toAdd a.left⟩
      map_one' := by ext <;> simp
      map_mul' a b := by
        ext
        · simp [TauCeti.HeisenbergGroup.mul_x]
        · simp [TauCeti.HeisenbergGroup.mul_y]
        · simp [β, TauCeti.HeisenbergGroup.mul_z, TauCeti.trivialMulDistribMulAction_smul] }
  refine Equiv.ofMonoidHom φ (MonoidHom.ext fun z ↦ ?_) (MonoidHom.ext fun a ↦ ?_)
  · rw [MonoidHom.comp_apply, TauCeti.FactorSet.groupExtension_inl]
    ext <;> simp [φ, TauCeti.FactorSet.inl_left, TauCeti.FactorSet.inl_right]
  · rw [MonoidHom.comp_apply, TauCeti.FactorSet.groupExtension_rightHom,
      TauCeti.FactorSet.rightHom_apply, heisenbergCentralExtension_rightHom]
    apply toAdd.injective; ext <;> simp [φ]

/-- Positive non-vacuity witness: for any odd prime $p \neq 2$, the non-split central extension
`heisenbergCentralExtension ℤ_[p]` satisfies `IsPadicAlternatingBilinearCocycle p`. -/
theorem isPadicAlternatingBilinearCocycle_heisenbergCentralExtension {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) :
    (heisenbergCentralExtension ℤ_[p]).IsPadicAlternatingBilinearCocycle p := by
  let _ := TauCeti.trivialMulDistribMulAction
    (Multiplicative (ℤ_[p] × ℤ_[p])) (Multiplicative ℤ_[p])
  exact (bilinearFactorSetHeisenbergEquiv ℤ_[p]).isPadicAlternatingBilinearCocycle_iff.mp
    (isPadicAlternatingBilinearCocycle_bilinearFactorSet hp (heisenbergBilinearMap ℤ_[p]))

/-- Positive non-vacuity witness: for any prime $p$, the non-split central extension
`heisenbergCentralExtension ℤ_[p]` admits a $\mathbb{Z}_p^\times$-weight action of weights
$(-2, -1)$. -/
theorem hasPadicUnitsWeightAction_heisenbergCentralExtension {p : ℕ} [Fact p.Prime] :
    (heisenbergCentralExtension ℤ_[p]).HasPadicUnitsWeightAction p := by
  let _ := TauCeti.trivialMulDistribMulAction
    (Multiplicative (ℤ_[p] × ℤ_[p])) (Multiplicative ℤ_[p])
  exact (hasPadicUnitsWeightAction_bilinearFactorSet (heisenbergBilinearMap ℤ_[p])).of_equiv
    (bilinearFactorSetHeisenbergEquiv ℤ_[p])

/-- Positive non-vacuity witness: for any odd prime $p \neq 2$, reduction modulo $p$ via
`TauCeti.HeisenbergGroup.map PadicInt.toZMod` realizes `heisenbergCentralExtension (ZMod p)` as a
mod-$p$ Heisenberg reduction of `heisenbergCentralExtension ℤ_[p]`. -/
theorem isModPHeisenbergReduction_heisenbergCentralExtension {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    IsModPHeisenbergReduction
      (PadicInt.toZMod.toAddMonoidHom.toMultiplicative)
      ((PadicInt.toZMod.toAddMonoidHom.prodMap PadicInt.toZMod.toAddMonoidHom).toMultiplicative)
      (heisenbergCentralExtension ℤ_[p])
      (heisenbergCentralExtension (ZMod p))
      (TauCeti.HeisenbergGroup.map (PadicInt.toZMod (p := p))) := by
  refine ⟨isAlternatingBilinearCocycle_heisenbergCentralExtension hp,
    MonoidHom.ext fun z ↦ ?_, MonoidHom.ext fun a ↦ ?_⟩
  · ext <;> simp [TauCeti.HeisenbergGroup.map_apply, AddMonoidHom.toMultiplicative]
  · apply toAdd.injective
    ext <;> simp [TauCeti.HeisenbergGroup.map_apply, AddMonoidHom.toMultiplicative]

end PadicWitnesses

end GroupExtension

end
