/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.EllipticCurve.QuadraticTwistTrace
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction

/-!
# Twist Reduction, Cusp-Congruence Propagation, and `x`-Line Surjectivity

This module develops four reusable components linking reduction homomorphisms, involutions on
abelian groups, characteristic-free `x`-line surjectivity of elliptic curves over finite fields, and
potential good reduction, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Cusp-congruence subgroups** (`AddMonoidHom.cuspCongruenceSubgroup`): preimages
   `(C.map red).comap red` propagate from generating sets, become `⊤` by pigeonhole on finite
   codomains when `red` is injective on `C` with `|N| ≤ |C|`, and admit injectivity obstructions.
2. **Involution decomposition and twist-sum homomorphism** (`AddMonoidHom.fixedAddSubgroup`,
   `AddMonoidHom.antiFixedAddSubgroup`, `AddMonoidHom.twistSumHom`): for an involution
   `σ : G →+ G`, `2 • G` always lies in the image of `G⁺ × G⁻ →+ G`, yielding an exact
   `2`-divisibility criterion for surjectivity.
3. **Characteristic-free `x`-line surjectivity and twist `2`-torsion**: over any finite field `F`
   (including `char F = 2`), `E.pointCount + |E(F)[2]| ≤ 2(|F| + 1)` with equality iff
   `E.IsXLineSurjective`; combined with `(E.quadraticTwist L)[2] ≃+ E[2]` and point-count
   complementarity, `E.IsXLineSurjective` holds iff every `F`-point of `E.quadraticTwist L` is
   `2`-torsion, forcing every anti-fixed `Q ∈ E(L)` to be `2`-torsion, `σ`-fixed, and in `E(F)`.
4. **Potential good reduction bridges and witnesses**: valuation-criterion bridges at the maximal
   ideal of a DVR, together with positive and negative witnesses over `ZMod 2`, `ZMod 3`, and
   `ℤ × ℤ`.

## Main definitions

* `AddMonoidHom.cuspCongruenceSubgroup`: the cusp-congruence subgroup `(C.map red).comap red`.
* `AddMonoidHom.fixedAddSubgroup`, `AddMonoidHom.antiFixedAddSubgroup`,
  `AddMonoidHom.twistSumHom`: the fixed and anti-fixed subgroups of an additive endomorphism and
  the twist-sum homomorphism `G⁺ × G⁻ →+ G`.
* `WeierstrassCurve.IsXLineSurjective`: predicate asserting that every abscissa `x : F` lifts to an
  affine point `(x, y)` on `E`.
* `WeierstrassCurve.twoTorsionQuadraticTwistAddEquiv`: additive equivalence
  `(E.quadraticTwist L)(F)[2] ≃+ E(F)[2]` for a separable quadratic extension `L/F`.

## Main results

* `AddMonoidHom.le_cuspCongruenceSubgroup`, `AddMonoidHom.cuspCongruenceSubgroup_mono`,
  `AddMonoidHom.cuspCongruenceSubgroup_idem`,
  `AddMonoidHom.cuspCongruenceSubgroup_eq_top_of_closure_le`,
  `AddMonoidHom.cuspCongruenceSubgroup_eq_top_of_sup_closure_eq_top`,
  `AddMonoidHom.forall_mem_cuspCongruenceSubgroup_iff_generators`,
  `AddMonoidHom.forall_mem_cuspCongruenceSubgroup_iff_of_closure_eq_top`,
  `AddMonoidHom.exists_mem_map_eq_of_injOn_of_card_le`,
  `AddMonoidHom.cuspCongruenceSubgroup_eq_top_of_injOn_of_card_le`,
  `AddMonoidHom.not_mem_cuspCongruenceSubgroup_of_injOn`: propagation, pigeonhole saturation, and
  injectivity obstructions for cusp-congruence subgroups.
* `AddMonoidHom.mem_fixedAddSubgroup_inf_antiFixedAddSubgroup_iff`,
  `AddMonoidHom.add_apply_mem_fixedAddSubgroup`, `AddMonoidHom.sub_apply_mem_antiFixedAddSubgroup`,
  `AddMonoidHom.two_smul_mem_range_twistSumHom`,
  `AddMonoidHom.surjective_twistSumHom_of_antiFixed_twoDiv`,
  `AddMonoidHom.antiFixed_twoDiv_of_surjective_twistSumHom`,
  `AddMonoidHom.surjective_twistSumHom_iff_antiFixed_twoDiv`: involution decomposition and exact
  surjectivity criterion for `twistSumHom`.
* `WeierstrassCurve.isXLineSurjective_variableChange_iff`,
  `WeierstrassCurve.card_fiber_eq_zero_of_not_exists`,
  `WeierstrassCurve.card_fiber_eq_one_of_negY_eq`,
  `WeierstrassCurve.card_fiber_eq_two_of_negY_ne`,
  `WeierstrassCurve.pointCount_add_card_twoTorsion_le`,
  `WeierstrassCurve.pointCount_add_card_twoTorsion_eq_iff_isXLineSurjective`,
  `WeierstrassCurve.pointMap_twoTorsionQuadraticTwistAddEquiv`,
  `WeierstrassCurve.pointMap_twoTorsionQuadraticTwistAddEquiv_symm`,
  `WeierstrassCurve.isXLineSurjective_iff_forall_two_smul_quadraticTwist_eq_zero`,
  `WeierstrassCurve.map_eq_self_of_map_eq_neg_of_isXLineSurjective`,
  `WeierstrassCurve.exists_map_ofId_eq_of_map_eq_neg_of_isXLineSurjective`: characteristic-free
  `x`-line surjectivity, quadratic-twist `2`-torsion criterion, and anti-fixed descent.
* `WeierstrassCurve.valuation_j_le_one_iff_isInteger_j`,
  `WeierstrassCurve.not_hasPotentialGoodReduction_iff_not_isInteger_j`,
  `WeierstrassCurve.not_hasGoodReduction_of_not_hasPotentialGoodReduction`,
  `WeierstrassCurve.valuation_j_le_one_iff_hasPotentialGoodReduction`,
  `WeierstrassCurve.one_lt_valuation_j_iff_not_hasPotentialGoodReduction`,
  `WeierstrassCurve.not_hasGoodReduction_of_one_lt_valuation_j`: valuation-criterion bridges for
  potential good reduction over a DVR.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009] (2009), 2nd ed., Graduate
  Texts in Mathematics **106**, Springer, Ch. III, §§1–2 and Ch. VII, §5 (Proposition VII.5.5),
  doi:10.1007/978-0-387-09494-6, ISBN 978-0-387-09493-9.

## Tags

elliptic curves, quadratic twist, potential good reduction, finite fields, two-torsion
-/

public section

/-! ### Section 1: Cusp-congruence subgroups and propagation -/

namespace AddMonoidHom

section CuspCongruence

variable {M N : Type*} [AddGroup M] [AddGroup N]

/-- The cusp-congruence subgroup `(C.map red).comap red` of `C` along `red : M →+ N`. -/
def cuspCongruenceSubgroup (red : M →+ N) (C : AddSubgroup M) : AddSubgroup M :=
  (C.map red).comap red

theorem cuspCongruenceSubgroup_def (red : M →+ N) (C : AddSubgroup M) :
    red.cuspCongruenceSubgroup C = (C.map red).comap red := (rfl)

@[simp, grind =]
theorem mem_cuspCongruenceSubgroup_iff (red : M →+ N) (C : AddSubgroup M) (x : M) :
    x ∈ red.cuspCongruenceSubgroup C ↔ ∃ c ∈ C, red c = red x := by
  simp [cuspCongruenceSubgroup]

/-- Every element of `C` lies in `red.cuspCongruenceSubgroup C`. -/
theorem le_cuspCongruenceSubgroup (red : M →+ N) (C : AddSubgroup M) :
    C ≤ red.cuspCongruenceSubgroup C :=
  fun c hc ↦ (mem_cuspCongruenceSubgroup_iff red C c).mpr ⟨c, hc, rfl⟩

/-- `cuspCongruenceSubgroup` is monotone in `C`. -/
theorem cuspCongruenceSubgroup_mono (red : M →+ N) {C₁ C₂ : AddSubgroup M} (h : C₁ ≤ C₂) :
    red.cuspCongruenceSubgroup C₁ ≤ red.cuspCongruenceSubgroup C₂ := fun x hx ↦ by
  obtain ⟨c, hc, hcx⟩ := (mem_cuspCongruenceSubgroup_iff red C₁ x).mp hx
  exact (mem_cuspCongruenceSubgroup_iff red C₂ x).mpr ⟨c, h hc, hcx⟩

/-- Taking the cusp-congruence subgroup is idempotent. -/
@[simp, grind =]
theorem cuspCongruenceSubgroup_idem (red : M →+ N) (C : AddSubgroup M) :
    red.cuspCongruenceSubgroup (red.cuspCongruenceSubgroup C) = red.cuspCongruenceSubgroup C := by
  refine le_antisymm ?_ (le_cuspCongruenceSubgroup red _)
  intro x hx
  obtain ⟨y, hy, hyx⟩ := (mem_cuspCongruenceSubgroup_iff red _ x).mp hx
  obtain ⟨c, hc, hcy⟩ := (mem_cuspCongruenceSubgroup_iff red C y).mp hy
  exact (mem_cuspCongruenceSubgroup_iff red C x).mpr ⟨c, hc, hcy.trans hyx⟩

/-- If `S ⊆ red.cuspCongruenceSubgroup C` generates `M`, then `red.cuspCongruenceSubgroup C = ⊤`.
-/
theorem cuspCongruenceSubgroup_eq_top_of_closure_le (red : M →+ N) (C : AddSubgroup M) {S : Set M}
    (hS : S ⊆ red.cuspCongruenceSubgroup C) (hgen : AddSubgroup.closure S = ⊤) :
    red.cuspCongruenceSubgroup C = ⊤ := by
  rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
  exact hS

/-- If `C ⊔ AddSubgroup.closure S = ⊤` and `S ⊆ red.cuspCongruenceSubgroup C`, then
`red.cuspCongruenceSubgroup C = ⊤`. -/
theorem cuspCongruenceSubgroup_eq_top_of_sup_closure_eq_top (red : M →+ N) (C : AddSubgroup M)
    {S : Set M} (hS : S ⊆ red.cuspCongruenceSubgroup C)
    (hgen : C ⊔ AddSubgroup.closure S = ⊤) :
    red.cuspCongruenceSubgroup C = ⊤ := by
  rw [eq_top_iff, ← hgen]
  exact sup_le (le_cuspCongruenceSubgroup red C) (by rwa [AddSubgroup.closure_le])

/-- **Generator propagation criterion**: when `C ⊔ AddSubgroup.closure gen = ⊤`, every `x : M`
belongs to `red.cuspCongruenceSubgroup C` iff every `x ∈ gen` does. -/
theorem forall_mem_cuspCongruenceSubgroup_iff_generators (red : M →+ N) (C : AddSubgroup M)
    {gen : Set M} (hgen : C ⊔ AddSubgroup.closure gen = ⊤) :
    (∀ x ∈ gen, x ∈ red.cuspCongruenceSubgroup C) ↔
      (∀ x : M, x ∈ red.cuspCongruenceSubgroup C) := by
  refine ⟨fun h x ↦ ?_, fun h x _ ↦ h x⟩
  rw [cuspCongruenceSubgroup_eq_top_of_sup_closure_eq_top red C h hgen]
  exact AddSubgroup.mem_top x

/-- Specialization of `forall_mem_cuspCongruenceSubgroup_iff_generators` when
`AddSubgroup.closure gen = ⊤`. -/
theorem forall_mem_cuspCongruenceSubgroup_iff_of_closure_eq_top (red : M →+ N) (C : AddSubgroup M)
    {gen : Set M} (hgen : AddSubgroup.closure gen = ⊤) :
    (∀ x ∈ gen, x ∈ red.cuspCongruenceSubgroup C) ↔
      (∀ x : M, x ∈ red.cuspCongruenceSubgroup C) :=
  forall_mem_cuspCongruenceSubgroup_iff_generators red C (by rw [hgen, sup_top_eq])

/-- **Pigeonhole surjectivity**: if `N` is finite, `red` is injective on `C`, and
`Nat.card N ≤ Nat.card C`, then every `y : N` is in the image of `C` under `red`. -/
theorem exists_mem_map_eq_of_injOn_of_card_le [Finite N] (red : M →+ N) (C : AddSubgroup M)
    (hinj : Set.InjOn red (C : Set M)) (hcard : Nat.card N ≤ Nat.card C) (y : N) :
    ∃ c ∈ C, red c = y := by
  let f : C → N := fun c ↦ red c.1
  have hf_inj : Function.Injective f := fun c₁ c₂ h ↦ Subtype.ext (hinj c₁.2 c₂.2 h)
  have : Fintype N := Fintype.ofFinite N
  have : Finite C := Finite.of_injective f hf_inj
  have : Fintype C := Fintype.ofFinite C
  have hcard' : Fintype.card N ≤ Fintype.card C := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  have heq : Fintype.card C = Fintype.card N :=
    le_antisymm (Fintype.card_le_of_injective f hf_inj) hcard'
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, heq⟩
  obtain ⟨⟨c, hc⟩, hcy⟩ := hf_bij.2 y
  exact ⟨c, hc, hcy⟩

/-- Under `[Finite N]`, `Set.InjOn red C`, and `Nat.card N ≤ Nat.card C`, we have
`red.cuspCongruenceSubgroup C = ⊤`. -/
theorem cuspCongruenceSubgroup_eq_top_of_injOn_of_card_le [Finite N] (red : M →+ N)
    (C : AddSubgroup M) (hinj : Set.InjOn red (C : Set M)) (hcard : Nat.card N ≤ Nat.card C) :
    red.cuspCongruenceSubgroup C = ⊤ := by
  rw [eq_top_iff]
  intro x _
  exact (mem_cuspCongruenceSubgroup_iff red C x).mpr
    (exists_mem_map_eq_of_injOn_of_card_le red C hinj hcard (red x))

/-- **Injectivity obstruction**: if `red` is injective on `TSub` with `C ≤ TSub`, then no element
of `TSub \ C` belongs to `red.cuspCongruenceSubgroup C`. -/
theorem not_mem_cuspCongruenceSubgroup_of_injOn (red : M →+ N) {C TSub : AddSubgroup M}
    (hCT : C ≤ TSub) (hinj : Set.InjOn red (TSub : Set M)) {t : M} (ht : t ∈ TSub)
    (hnot : t ∉ C) : t ∉ red.cuspCongruenceSubgroup C := by
  intro hmem
  obtain ⟨c, hc, hct⟩ := (mem_cuspCongruenceSubgroup_iff red C t).mp hmem
  exact hnot ((hinj (hCT hc) ht hct) ▸ hc)

end CuspCongruence

/-! ### Section 2: Involution decomposition and the quadratic-twist sum homomorphism -/

section InvolutionSum

variable {G : Type*} [AddCommGroup G]

/-- The fixed subgroup `G⁺ = ker(σ - id)` of `σ : G →+ G`. -/
def fixedAddSubgroup (σ : G →+ G) : AddSubgroup G := (σ - AddMonoidHom.id G).ker

theorem fixedAddSubgroup_def (σ : G →+ G) :
    σ.fixedAddSubgroup = (σ - AddMonoidHom.id G).ker := (rfl)

@[simp, grind =]
theorem mem_fixedAddSubgroup_iff (σ : G →+ G) (x : G) :
    x ∈ σ.fixedAddSubgroup ↔ σ x = x := by simp [fixedAddSubgroup, sub_eq_zero]

/-- The anti-fixed subgroup `G⁻ = ker(σ + id)` of `σ : G →+ G`. -/
def antiFixedAddSubgroup (σ : G →+ G) : AddSubgroup G := (σ + AddMonoidHom.id G).ker

theorem antiFixedAddSubgroup_def (σ : G →+ G) :
    σ.antiFixedAddSubgroup = (σ + AddMonoidHom.id G).ker := (rfl)

@[simp, grind =]
theorem mem_antiFixedAddSubgroup_iff (σ : G →+ G) (x : G) :
    x ∈ σ.antiFixedAddSubgroup ↔ σ x = -x := by simp [antiFixedAddSubgroup, add_eq_zero_iff_eq_neg]

/-- The twist sum homomorphism `G⁺ × G⁻ →+ G`, `(x, y) ↦ x.1 + y.1`. -/
def twistSumHom (σ : G →+ G) : σ.fixedAddSubgroup × σ.antiFixedAddSubgroup →+ G where
  toFun p := p.1.1 + p.2.1
  map_zero' := zero_add 0
  map_add' p q := add_add_add_comm p.1.1 q.1.1 p.2.1 q.2.1

@[simp, grind =]
theorem twistSumHom_apply (σ : G →+ G) (p : σ.fixedAddSubgroup × σ.antiFixedAddSubgroup) :
    σ.twistSumHom p = p.1.1 + p.2.1 := (rfl)

/-- Membership characterization for the range of `σ.twistSumHom`. -/
theorem mem_range_twistSumHom_iff (σ : G →+ G) (x : G) :
    x ∈ σ.twistSumHom.range ↔
      ∃ a ∈ σ.fixedAddSubgroup, ∃ b ∈ σ.antiFixedAddSubgroup, a + b = x := by
  constructor
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩; exact ⟨a, ha, b, hb, hab⟩
  · rintro ⟨a, ha, b, hb, hab⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩

/-- `G⁺ ⊓ G⁻` consists precisely of the `σ`-fixed `2`-torsion elements. -/
theorem mem_fixedAddSubgroup_inf_antiFixedAddSubgroup_iff (σ : G →+ G) (x : G) :
    x ∈ σ.fixedAddSubgroup ⊓ σ.antiFixedAddSubgroup ↔ σ x = x ∧ 2 • x = 0 := by
  rw [AddSubgroup.mem_inf, mem_fixedAddSubgroup_iff, mem_antiFixedAddSubgroup_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [two_nsmul, add_eq_zero_iff_eq_neg.mpr (h1.symm.trans h2)]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h1.trans (eq_neg_of_add_eq_zero_left (by rwa [← two_nsmul]))⟩

/-- For an involution `σ`, `x + σ x ∈ G⁺`. -/
theorem add_apply_mem_fixedAddSubgroup {σ : G →+ G} (hσ : ∀ x, σ (σ x) = x) (x : G) :
    x + σ x ∈ σ.fixedAddSubgroup := by
  rw [mem_fixedAddSubgroup_iff, map_add, hσ, add_comm]

/-- For an involution `σ`, `x - σ x ∈ G⁻`. -/
theorem sub_apply_mem_antiFixedAddSubgroup {σ : G →+ G} (hσ : ∀ x, σ (σ x) = x) (x : G) :
    x - σ x ∈ σ.antiFixedAddSubgroup := by
  rw [mem_antiFixedAddSubgroup_iff, map_sub, hσ, neg_sub]

/-- For an involution `σ`, `2 • x` always lies in the range of `σ.twistSumHom`. -/
theorem two_smul_mem_range_twistSumHom {σ : G →+ G} (hσ : ∀ x, σ (σ x) = x) (x : G) :
    2 • x ∈ σ.twistSumHom.range := by
  rw [mem_range_twistSumHom_iff]
  refine ⟨x + σ x, add_apply_mem_fixedAddSubgroup hσ x,
    x - σ x, sub_apply_mem_antiFixedAddSubgroup hσ x, ?_⟩
  rw [two_nsmul]; abel

/-- **Sufficient surjectivity criterion for `twistSumHom`**: under `σ² = id`, `G[2] ≤ G⁺`, and
`G⁺ = G⁺[2] + 2 • G⁺`, if every element of `G⁻ ∩ 2 • G` is `2`-divisible in `G⁻`, then
`σ.twistSumHom : G⁺ × G⁻ →+ G` is surjective. -/
theorem surjective_twistSumHom_of_antiFixed_twoDiv {σ : G →+ G}
    (hσ : ∀ x, σ (σ x) = x) (h2_fix : ∀ x : G, 2 • x = 0 → σ x = x)
    (hplus : ∀ c ∈ σ.fixedAddSubgroup,
      ∃ t ∈ σ.fixedAddSubgroup, 2 • t = 0 ∧ ∃ c' ∈ σ.fixedAddSubgroup, c = t + 2 • c')
    (hminus : ∀ r ∈ σ.antiFixedAddSubgroup,
      (∃ p : G, 2 • p = r) → ∃ r' ∈ σ.antiFixedAddSubgroup, 2 • r' = r) :
    Function.Surjective σ.twistSumHom := by
  intro x
  obtain ⟨t, _, ht2, c', hc'_fix, hc_eq⟩ := hplus (x + σ x) (add_apply_mem_fixedAddSubgroup hσ x)
  have hc' : σ c' = c' := (mem_fixedAddSubgroup_iff σ c').mp hc'_fix
  have hp_sum : (x - c') + σ (x - c') = t := by
    have h1 : (x - c') + (σ x - c') = (x + σ x) - 2 • c' := by rw [two_nsmul]; abel
    rw [map_sub, hc', h1, hc_eq]; abel
  have h2p_anti : 2 • (x - c') ∈ σ.antiFixedAddSubgroup := by
    rw [mem_antiFixedAddSubgroup_iff, map_nsmul, eq_sub_of_add_eq' hp_sum, smul_sub, ht2, zero_sub]
  obtain ⟨r', hr'_anti, hr'_eq⟩ := hminus (2 • (x - c')) h2p_anti ⟨x - c', rfl⟩
  have hz_fix : (x - c') - r' ∈ σ.fixedAddSubgroup :=
    (mem_fixedAddSubgroup_iff σ _).mpr
      (h2_fix _ (by rw [smul_sub, hr'_eq, sub_self]))
  refine ⟨(⟨c' + ((x - c') - r'), σ.fixedAddSubgroup.add_mem hc'_fix hz_fix⟩, ⟨r', hr'_anti⟩), ?_⟩
  rw [twistSumHom_apply]
  change c' + ((x - c') - r') + r' = x
  abel

/-- **Necessary direction for surjectivity of `twistSumHom`**: if `σ.twistSumHom` is surjective and
`G⁺` has no elements of order `4`, then every element of `G⁻ ∩ 2 • G` is `2`-divisible in `G⁻`. -/
theorem antiFixed_twoDiv_of_surjective_twistSumHom {σ : G →+ G}
    (hsurj : Function.Surjective σ.twistSumHom)
    (hno4 : ∀ c ∈ σ.fixedAddSubgroup, 4 • c = 0 → 2 • c = 0)
    {r : G} (hr : r ∈ σ.antiFixedAddSubgroup) (hdiv : ∃ p : G, 2 • p = r) :
    ∃ r' ∈ σ.antiFixedAddSubgroup, 2 • r' = r := by
  obtain ⟨p, hp⟩ := hdiv
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩ := hsurj p
  rw [twistSumHom_apply] at hab
  have hr_eq : 2 • a + 2 • b = r := by rw [← smul_add, hab, hp]
  have h2a_anti : 2 • a ∈ σ.antiFixedAddSubgroup := by
    rw [eq_sub_of_add_eq hr_eq]
    exact σ.antiFixedAddSubgroup.sub_mem hr (σ.antiFixedAddSubgroup.nsmul_mem hb 2)
  have h4a : 4 • a = 0 := by
    have hinf := (mem_fixedAddSubgroup_inf_antiFixedAddSubgroup_iff σ (2 • a)).mp
      ⟨σ.fixedAddSubgroup.nsmul_mem ha 2, h2a_anti⟩
    simpa [smul_smul] using hinf.2
  exact ⟨b, hb, by rw [← hr_eq, hno4 a ha h4a, zero_add]⟩

/-- **Exact surjectivity criterion for `twistSumHom`**: under `σ² = id`, `G[2] ≤ G⁺`,
`G⁺ = G⁺[2] + 2 • G⁺`, and no order-`4` elements in `G⁺`, `σ.twistSumHom` is surjective iff every
element of `G⁻ ∩ 2 • G` is `2`-divisible in `G⁻`. -/
theorem surjective_twistSumHom_iff_antiFixed_twoDiv {σ : G →+ G}
    (hσ : ∀ x, σ (σ x) = x) (h2_fix : ∀ x : G, 2 • x = 0 → σ x = x)
    (hplus : ∀ c ∈ σ.fixedAddSubgroup,
      ∃ t ∈ σ.fixedAddSubgroup, 2 • t = 0 ∧ ∃ c' ∈ σ.fixedAddSubgroup, c = t + 2 • c')
    (hno4 : ∀ c ∈ σ.fixedAddSubgroup, 4 • c = 0 → 2 • c = 0) :
    Function.Surjective σ.twistSumHom ↔
      (∀ r ∈ σ.antiFixedAddSubgroup,
        (∃ p : G, 2 • p = r) → ∃ r' ∈ σ.antiFixedAddSubgroup, 2 • r' = r) :=
  ⟨fun hsurj _ hr hdiv ↦ antiFixed_twoDiv_of_surjective_twistSumHom hsurj hno4 hr hdiv,
    surjective_twistSumHom_of_antiFixed_twoDiv hσ h2_fix hplus⟩

end InvolutionSum

end AddMonoidHom

/-! ### Section 3: Characteristic-free `x`-line surjectivity and quadratic twist `2`-torsion -/

namespace WeierstrassCurve

open WeierstrassCurve.Affine

section XLineSurjective

variable {F : Type*} [Field F] (E : WeierstrassCurve F)

/-- A Weierstrass curve `E` over a field `F` is **`x`-line surjective** if every `x : F` is the
abscissa of at least one affine solution `(x, y)` of the Weierstrass equation. -/
def IsXLineSurjective : Prop :=
  ∀ x : F, ∃ y : F, E.toAffine.Equation x y

theorem isXLineSurjective_def :
    E.IsXLineSurjective ↔ ∀ x : F, ∃ y : F, E.toAffine.Equation x y :=
  Iff.rfl

/-- Coordinate characterization of `IsXLineSurjective` via the Weierstrass equation. -/
theorem isXLineSurjective_iff :
    E.IsXLineSurjective ↔
      ∀ x : F, ∃ y : F,
        y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ := by
  simp_rw [IsXLineSurjective, Affine.equation_iff]

/-- `IsXLineSurjective` is invariant under admissible Weierstrass variable changes. -/
@[simp, grind =]
theorem isXLineSurjective_variableChange_iff (C : VariableChange F) :
    (C • E).IsXLineSurjective ↔ E.IsXLineSurjective := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  constructor
  · intro h x
    set x' : F := ((C.u : F) ^ 2)⁻¹ * (x - C.r)
    obtain ⟨y', hy'⟩ := h x'
    have hx : (C.u : F) ^ 2 * x' + C.r = x := by dsimp only [x']; field_simp; ring
    refine ⟨(C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t, ?_⟩
    have hvar := (Affine.variableChange_equation E C x' y').mpr hy'
    rwa [hx] at hvar
  · intro h x'
    obtain ⟨y, hy⟩ := h ((C.u : F) ^ 2 * x' + C.r)
    set y' : F := ((C.u : F) ^ 3)⁻¹ * (y - (C.u : F) ^ 2 * C.s * x' - C.t)
    have hy_eq : (C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t = y := by
      dsimp only [y']; field_simp; ring
    exact ⟨y', (Affine.variableChange_equation E C x' y').mp (by rwa [hy_eq])⟩

/-- If no `y : F` solves the Weierstrass equation at `x`, the fiber has cardinality `0`. -/
theorem card_fiber_eq_zero_of_not_exists {x : F} (h : ¬ ∃ y : F, E.toAffine.Equation x y) :
    Nat.card {y : F // E.toAffine.Equation x y} = 0 := by
  have : IsEmpty {y : F // E.toAffine.Equation x y} := ⟨fun ⟨y, hy⟩ ↦ h ⟨y, hy⟩⟩
  exact Nat.card_eq_zero.mpr (Or.inl this)

/-- If `(x, y₀)` solves the Weierstrass equation with `negY x y₀ = y₀`, the fiber has card `1`. -/
theorem card_fiber_eq_one_of_negY_eq {x y₀ : F} (hy₀ : E.toAffine.Equation x y₀)
    (hneg : E.toAffine.negY x y₀ = y₀) :
    Nat.card {y : F // E.toAffine.Equation x y} = 1 := by
  have : Unique {y : F // E.toAffine.Equation x y} :=
    ⟨⟨⟨y₀, hy₀⟩⟩, fun ⟨y, hy⟩ ↦ Subtype.ext <| by
      rcases E.toAffine.Y_eq_of_X_eq hy hy₀ rfl with rfl | h
      · rfl
      · exact h.trans hneg⟩
  exact Nat.card_unique

/-- If `(x, y₀)` solves the Weierstrass equation with `negY x y₀ ≠ y₀`, the fiber has card `2`. -/
theorem card_fiber_eq_two_of_negY_ne {x y₀ : F} (hy₀ : E.toAffine.Equation x y₀)
    (hneg : E.toAffine.negY x y₀ ≠ y₀) :
    Nat.card {y : F // E.toAffine.Equation x y} = 2 := by
  classical
  have hy₁ : E.toAffine.Equation x (E.toAffine.negY x y₀) :=
    (E.toAffine.equation_neg x y₀).mpr hy₀
  let e : Bool ≃ {y : F // E.toAffine.Equation x y} :=
    { toFun b := if b then ⟨y₀, hy₀⟩ else ⟨E.toAffine.negY x y₀, hy₁⟩
      invFun p := decide (p.1 = y₀)
      left_inv b := by
        cases b
        · exact decide_eq_false hneg
        · exact decide_eq_true rfl
      right_inv p := by
        rcases p with ⟨y, hy⟩
        rcases E.toAffine.Y_eq_of_X_eq hy hy₀ rfl with rfl | h
        · simp only [decide_true, ↓reduceIte]
        · subst h
          have : decide (E.toAffine.negY x y₀ = y₀) = false := decide_eq_false hneg
          simp only [this, Bool.false_eq_true, ↓reduceIte] }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma card_fiber_add_twoTorsion_fiber (x : F) :
    let a := Nat.card {y : F // E.toAffine.Equation x y}
    let t := Nat.card {y : F // E.toAffine.Equation x y ∧ E.toAffine.negY x y = y}
    (a + t ≤ 2) ∧ (a + t = 2 ↔ ∃ y : F, E.toAffine.Equation x y) := by
  by_cases hex : ∃ y : F, E.toAffine.Equation x y
  · obtain ⟨y₀, hy₀⟩ := hex
    by_cases hneg : E.toAffine.negY x y₀ = y₀
    · have ha := E.card_fiber_eq_one_of_negY_eq hy₀ hneg
      have ht : Nat.card {y : F // E.toAffine.Equation x y ∧ E.toAffine.negY x y = y} = 1 := by
        have : Unique {y : F // E.toAffine.Equation x y ∧ E.toAffine.negY x y = y} :=
          ⟨⟨⟨y₀, hy₀, hneg⟩⟩, fun ⟨y, hy, _⟩ ↦ Subtype.ext <| by
            rcases E.toAffine.Y_eq_of_X_eq hy hy₀ rfl with rfl | h
            · rfl
            · exact h.trans hneg⟩
        exact Nat.card_unique
      dsimp only; rw [ha, ht]; exact ⟨le_rfl, ⟨fun _ ↦ ⟨y₀, hy₀⟩, fun _ ↦ rfl⟩⟩
    · have ha := E.card_fiber_eq_two_of_negY_ne hy₀ hneg
      have ht : Nat.card {y : F // E.toAffine.Equation x y ∧ E.toAffine.negY x y = y} = 0 := by
        have : IsEmpty {y : F // E.toAffine.Equation x y ∧ E.toAffine.negY x y = y} :=
          ⟨fun ⟨y, hy, hny⟩ ↦ by
            rcases E.toAffine.Y_eq_of_X_eq hy hy₀ rfl with rfl | h
            · exact hneg hny
            · rw [h, E.toAffine.negY_negY] at hny; exact hneg hny.symm⟩
        exact Nat.card_eq_zero.mpr (Or.inl this)
      dsimp only; rw [ha, ht]; exact ⟨le_rfl, ⟨fun _ ↦ ⟨y₀, hy₀⟩, fun _ ↦ rfl⟩⟩
  · have ha := E.card_fiber_eq_zero_of_not_exists hex
    have ht : Nat.card {y : F // E.toAffine.Equation x y ∧ E.toAffine.negY x y = y} = 0 := by
      have : IsEmpty {y : F // E.toAffine.Equation x y ∧ E.toAffine.negY x y = y} :=
        ⟨fun ⟨y, hy, _⟩ ↦ hex ⟨y, hy⟩⟩
      exact Nat.card_eq_zero.mpr (Or.inl this)
    dsimp only; rw [ha, ht]; exact ⟨by omega, ⟨fun h ↦ by omega, fun h ↦ absurd h hex⟩⟩

private lemma card_twoTorsion_eq_card_affine_add_one [DecidableEq F] [Finite F] [E.IsElliptic] :
    Nat.card (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker =
      Nat.card {p : F × F // E.toAffine.Equation p.1 p.2 ∧ E.toAffine.negY p.1 p.2 = p.2} + 1 := by
  let e : (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker ≃
      Option {p : F × F // E.toAffine.Equation p.1 p.2 ∧ E.toAffine.negY p.1 p.2 = p.2} :=
    { toFun q := match q with
        | ⟨.zero, _⟩ => none
        | ⟨.some x y hns, hq⟩ =>
          some ⟨(x, y), hns.left, by
            have h2 : (2 : ℕ) • (Affine.Point.some x y hns : E.toAffine.Point) = 0 := hq
            rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some,
              Affine.Point.some.injEq] at h2
            exact h2.2.symm⟩
      invFun o := match o with
        | none => ⟨0, by simp⟩
        | some ⟨⟨x, y⟩, heq, hneg⟩ =>
          ⟨Affine.Point.some x y (E.toAffine.equation_iff_nonsingular.mp heq), by
            change (2 : ℕ) • Affine.Point.some x y _ = 0
            rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq]
            exact ⟨rfl, hneg.symm⟩⟩
      left_inv q := by rcases q with ⟨_ | ⟨x, y, hns⟩, hq⟩ <;> rfl
      right_inv o := by rcases o with _ | ⟨⟨x, y⟩, heq, hneg⟩ <;> rfl }
  rw [Nat.card_congr e, Finite.card_option]

omit [Field F] in
private lemma card_prod_subtype_eq_sum_fiber [Fintype F] (P : F → F → Prop) :
    Nat.card {p : F × F // P p.1 p.2} = ∑ x : F, Nat.card {y : F // P x y} := by
  let e : {p : F × F // P p.1 p.2} ≃ Σ x : F, {y : F // P x y} :=
    { toFun p := ⟨p.1.1, p.1.2, p.2⟩, invFun q := ⟨(q.1, q.2.1), q.2.2⟩
      left_inv _ := rfl, right_inv _ := rfl }
  classical
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ (Nat.card_eq_fintype_card).symm

private lemma pointCount_add_card_twoTorsion_eq_sum [DecidableEq F] [Fintype F] [E.IsElliptic] :
    E.pointCount + Nat.card (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker =
      (∑ x : F, (Nat.card {y : F // E.toAffine.Equation x y} +
        Nat.card {y : F // E.toAffine.Equation x y ∧ E.toAffine.negY x y = y})) + 2 := by
  rw [E.pointCount_def, E.card_twoTorsion_eq_card_affine_add_one,
    card_prod_subtype_eq_sum_fiber (fun x y ↦ E.toAffine.Equation x y),
    card_prod_subtype_eq_sum_fiber (fun x y ↦ E.toAffine.Equation x y ∧ E.toAffine.negY x y = y),
    Finset.sum_add_distrib]
  omega

/-- **Characteristic-free fiber-sum upper bound**: for any elliptic curve `E` over a finite field
`F` (including `char F = 2`), `E.pointCount + |E(F)[2]| ≤ 2(|F| + 1)`. -/
theorem pointCount_add_card_twoTorsion_le [DecidableEq F] [Finite F] [E.IsElliptic] :
    E.pointCount + Nat.card (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker ≤
      2 * (Nat.card F + 1) := by
  have : Fintype F := Fintype.ofFinite F
  rw [E.pointCount_add_card_twoTorsion_eq_sum, Nat.card_eq_fintype_card]
  have hsum : (∑ x : F, (Nat.card {y : F // E.toAffine.Equation x y} +
      Nat.card {y : F // E.toAffine.Equation x y ∧ E.toAffine.negY x y = y})) ≤ ∑ _ : F, 2 :=
    Finset.sum_le_sum fun x _ ↦ (E.card_fiber_add_twoTorsion_fiber x).1
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum
  omega

/-- **Characteristic-free `x`-line surjectivity identity**: for any elliptic curve `E` over a finite
field `F` (including `char F = 2`), `E.pointCount + |E(F)[2]| = 2(|F| + 1)` iff
`E.IsXLineSurjective`. -/
theorem pointCount_add_card_twoTorsion_eq_iff_isXLineSurjective [DecidableEq F] [Finite F]
    [E.IsElliptic] :
    E.pointCount + Nat.card (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker =
      2 * (Nat.card F + 1) ↔ E.IsXLineSurjective := by
  have : Fintype F := Fintype.ofFinite F
  rw [E.pointCount_add_card_twoTorsion_eq_sum, Nat.card_eq_fintype_card, isXLineSurjective_def]
  have hcard : ∑ _ : F, 2 = 2 * Fintype.card F := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [show (∑ x : F, (Nat.card {y : F // E.toAffine.Equation x y} +
        Nat.card {y : F // E.toAffine.Equation x y ∧ E.toAffine.negY x y = y})) + 2 =
      2 * (Fintype.card F + 1) ↔
      (∑ x : F, (Nat.card {y : F // E.toAffine.Equation x y} +
        Nat.card {y : F // E.toAffine.Equation x y ∧ E.toAffine.negY x y = y})) = ∑ _ : F, 2 by
    omega]
  rw [Finset.sum_eq_sum_iff_of_le (fun x _ ↦ (E.card_fiber_add_twoTorsion_fiber x).1)]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun x ↦ (E.card_fiber_add_twoTorsion_fiber x).2

end XLineSurjective

section QuadraticTwistTwoTorsion

section PointMapHelpers

variable {F : Type*} [Field F] (L : Type*) [Field L] [Algebra F L]

private lemma pointMap_injective (W : WeierstrassCurve F) :
    Function.Injective (W.toAffine.pointMap L) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · rw [← Affine.Point.zero_def, map_zero, Affine.pointMap_some] at h; cases h
  · rw [← Affine.Point.zero_def, map_zero, Affine.pointMap_some] at h; cases h
  · rw [Affine.pointMap_some, Affine.pointMap_some, Affine.Point.some.injEq] at h
    exact (Affine.Point.some.injEq ..).mpr
      ⟨(algebraMap F L).injective h.1, (algebraMap F L).injective h.2⟩

private lemma pointMap_add [instF : DecidableEq F] [instL : DecidableEq L]
    (W : WeierstrassCurve F) (P Q : W.toAffine.Point) :
    W.toAffine.pointMap L (P + Q) = W.toAffine.pointMap L P + W.toAffine.pointMap L Q := by
  obtain rfl : instF = Classical.decEq F := Subsingleton.elim _ _
  obtain rfl : instL = Classical.decEq L := Subsingleton.elim _ _
  let _ : DecidableEq F := Classical.decEq F
  let _ : DecidableEq L := Classical.decEq L
  exact (W.toAffine.pointMap L).map_add' P Q

private lemma pointMap_nsmul [instF : DecidableEq F] [instL : DecidableEq L]
    (W : WeierstrassCurve F) (n : ℕ) (P : W.toAffine.Point) :
    W.toAffine.pointMap L (n • P) = n • W.toAffine.pointMap L P := by
  induction n with
  | zero => simp only [zero_smul, map_zero]
  | succ k ih => rw [succ_nsmul, succ_nsmul, pointMap_add, ih]

private lemma map_pointMap_eq_self [DecidableEq L] (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L)
    (P : W.toAffine.Point) :
    Affine.Point.map σ.toAlgHom (W.toAffine.pointMap L P) = W.toAffine.pointMap L P := by
  rcases P with _ | ⟨x, y, hns⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero]
  · rw [Affine.pointMap_some, Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨σ.commutes x, σ.commutes y⟩

private lemma exists_pointMap_eq_of_map_eq [Algebra.IsQuadraticExtension F L] [DecidableEq L]
    (W : WeierstrassCurve F) {σ : L ≃ₐ[F] L} (hσ : σ ≠ 1) {Q : (W.baseChange L).toAffine.Point}
    (hQ : Affine.Point.map σ.toAlgHom Q = Q) :
    ∃ P : W.toAffine.Point, W.toAffine.pointMap L P = Q := by
  have : DecidableEq F := Classical.decEq F
  obtain ⟨P', hP'⟩ := Affine.Point.exists_baseChange_eq_of_map_eq (W := W) L hσ hQ
  refine ⟨(Affine.Point.equivBaseChangeSelf W.toAffine).symm P', ?_⟩
  rcases P' with _ | ⟨x, y, hns⟩
  · rw [← Affine.Point.zero_def, map_zero] at hP'
    rw [← Affine.Point.zero_def, map_zero, map_zero]
    exact hP'
  · have hsome : (Affine.Point.equivBaseChangeSelf W.toAffine).symm (.some x y hns) =
        .some x y (W.toAffine.baseChange_self ▸ hns) := by
      apply (Affine.Point.equivBaseChangeSelf W.toAffine).injective
      rw [AddEquiv.apply_symm_apply, Affine.Point.equivBaseChangeSelf_some]
    rw [hsome, Affine.pointMap_some, ← hP', Affine.Point.map_some]
    rfl

private lemma not_fixed_of_ne_one {σ : L ≃ₐ[F] L} (hσ : σ ≠ 1) :
    ¬ ∀ x : L, σ (algebraMap L L x) = algebraMap L L x :=
  fun h ↦ hσ <| AlgEquiv.ext fun x ↦ by simpa [Algebra.algebraMap_self] using h x

end PointMapHelpers

variable {F : Type*} [Field F] (E : WeierstrassCurve F)
variable (L : Type*) [Field L] [Algebra F L] [Algebra.IsQuadraticExtension F L]

private lemma twoTorsion_twist_exists_image [DecidableEq F] [DecidableEq L]
    [Algebra.IsSeparable F L]
    (P : (nsmulAddMonoidHom (α := (E.quadraticTwist L).toAffine.Point) 2).ker) :
    ∃ Q : (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker,
      E.toAffine.pointMap L Q.1 =
        (E.quadraticTwistPointEquiv L L) ((E.quadraticTwist L).toAffine.pointMap L P.1) := by
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one F L
  set P_L := (E.quadraticTwist L).toAffine.pointMap L P.1
  set Q_L := E.quadraticTwistPointEquiv L L P_L
  have hP2 : (2 : ℕ) • P.1 = 0 := P.2
  have h2PL : (2 : ℕ) • P_L = 0 := by rw [← pointMap_nsmul L _ 2 P.1, hP2, map_zero]
  have h2QL : (2 : ℕ) • Q_L = 0 := by rw [← map_nsmul, h2PL, map_zero]
  have hnegQL : -Q_L = Q_L := neg_eq_iff_add_eq_zero.mpr (by rwa [← two_nsmul])
  have hfixQL : Affine.Point.map σ.toAlgHom Q_L = Q_L := by
    have hanti :=
      E.quadraticTwistPointEquiv_map_eq_neg_map_of_not_fixed L L (not_fixed_of_ne_one L hσ) P_L
    rw [map_pointMap_eq_self L (E.quadraticTwist L) σ P.1] at hanti
    exact (neg_eq_iff_eq_neg.mp hanti.symm).trans hnegQL
  obtain ⟨Q, hQ⟩ := exists_pointMap_eq_of_map_eq L E hσ hfixQL
  exact ⟨⟨Q, pointMap_injective L E
    (by rw [nsmulAddMonoidHom_apply, pointMap_nsmul, map_zero, hQ, h2QL])⟩, hQ⟩

private lemma twoTorsion_twist_exists_preimage [DecidableEq F] [DecidableEq L]
    [Algebra.IsSeparable F L]
    (Q : (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker) :
    ∃ P : (nsmulAddMonoidHom (α := (E.quadraticTwist L).toAffine.Point) 2).ker,
      (E.quadraticTwist L).toAffine.pointMap L P.1 =
        (E.quadraticTwistPointEquiv L L).symm (E.toAffine.pointMap L Q.1) := by
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one F L
  set Q_L := E.toAffine.pointMap L Q.1
  set P_L := (E.quadraticTwistPointEquiv L L).symm Q_L
  have hQ2 : (2 : ℕ) • Q.1 = 0 := Q.2
  have h2QL : (2 : ℕ) • Q_L = 0 := by rw [← pointMap_nsmul L E 2 Q.1, hQ2, map_zero]
  have hnegQL : -Q_L = Q_L := neg_eq_iff_add_eq_zero.mpr (by rwa [← two_nsmul])
  have hfixPL : Affine.Point.map σ.toAlgHom P_L = P_L := by
    apply (E.quadraticTwistPointEquiv L L).injective
    have hanti :=
      E.quadraticTwistPointEquiv_map_eq_neg_map_of_not_fixed L L (not_fixed_of_ne_one L hσ) P_L
    rw [hanti, AddEquiv.apply_symm_apply, map_pointMap_eq_self L E σ Q.1, hnegQL]
  obtain ⟨P, hP⟩ := exists_pointMap_eq_of_map_eq L (E.quadraticTwist L) hσ hfixPL
  exact ⟨⟨P, pointMap_injective L (E.quadraticTwist L)
    (by rw [nsmulAddMonoidHom_apply, pointMap_nsmul, map_zero, hP, ← map_nsmul, h2QL, map_zero])⟩,
    hP⟩

/-- **`2`-torsion isomorphism for quadratic twists**: over any field `F` and any separable
quadratic extension `L/F`, `E.quadraticTwistPointEquiv L L` becomes Galois-equivariant on
`2`-torsion (`-P = P`), descending to `(E.quadraticTwist L)(F)[2] ≃+ E(F)[2]`. -/
noncomputable def twoTorsionQuadraticTwistAddEquiv [DecidableEq F] [Algebra.IsSeparable F L] :
    (nsmulAddMonoidHom (α := (E.quadraticTwist L).toAffine.Point) 2).ker ≃+
      (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker :=
  let _ : DecidableEq L := Classical.decEq L
  { toFun P := (E.twoTorsion_twist_exists_image L P).choose
    invFun Q := (E.twoTorsion_twist_exists_preimage L Q).choose
    left_inv P := by
      apply Subtype.ext
      apply pointMap_injective L (E.quadraticTwist L)
      rw [(E.twoTorsion_twist_exists_preimage L _).choose_spec,
        (E.twoTorsion_twist_exists_image L P).choose_spec, AddEquiv.symm_apply_apply]
    right_inv Q := by
      apply Subtype.ext
      apply pointMap_injective L E
      rw [(E.twoTorsion_twist_exists_image L _).choose_spec,
        (E.twoTorsion_twist_exists_preimage L Q).choose_spec, AddEquiv.apply_symm_apply]
    map_add' P₁ P₂ := by
      apply Subtype.ext
      apply pointMap_injective L E
      change E.toAffine.pointMap L _ = E.toAffine.pointMap L (_ + _)
      rw [pointMap_add, (E.twoTorsion_twist_exists_image L (P₁ + P₂)).choose_spec,
        (E.twoTorsion_twist_exists_image L P₁).choose_spec,
        (E.twoTorsion_twist_exists_image L P₂).choose_spec, ← map_add]
      congr 1
      exact pointMap_add L (E.quadraticTwist L) P₁.1 P₂.1 }

/-- Compatibility of `twoTorsionQuadraticTwistAddEquiv` with `quadraticTwistPointEquiv` after
base change to `L`. -/
theorem pointMap_twoTorsionQuadraticTwistAddEquiv [DecidableEq F] [Algebra.IsSeparable F L]
    [inst : DecidableEq L]
    (P : (nsmulAddMonoidHom (α := (E.quadraticTwist L).toAffine.Point) 2).ker) :
    E.toAffine.pointMap L (E.twoTorsionQuadraticTwistAddEquiv L P).1 =
      (E.quadraticTwistPointEquiv L L) ((E.quadraticTwist L).toAffine.pointMap L P.1) := by
  obtain rfl : inst = Classical.decEq L := Subsingleton.elim _ _
  let _ : DecidableEq L := Classical.decEq L
  exact (E.twoTorsion_twist_exists_image L P).choose_spec

/-- Compatibility of `(twoTorsionQuadraticTwistAddEquiv).symm` with
`(quadraticTwistPointEquiv).symm` after base change to `L`. -/
theorem pointMap_twoTorsionQuadraticTwistAddEquiv_symm [DecidableEq F] [Algebra.IsSeparable F L]
    [inst : DecidableEq L]
    (Q : (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker) :
    (E.quadraticTwist L).toAffine.pointMap L ((E.twoTorsionQuadraticTwistAddEquiv L).symm Q).1 =
      (E.quadraticTwistPointEquiv L L).symm (E.toAffine.pointMap L Q.1) := by
  obtain rfl : inst = Classical.decEq L := Subsingleton.elim _ _
  let _ : DecidableEq L := Classical.decEq L
  exact (E.twoTorsion_twist_exists_preimage L Q).choose_spec

/-- **Quadratic twist `2`-torsion criterion for `x`-line surjectivity**: over any finite field `F`
(including `char F = 2`) and separable quadratic extension `L/F`, `E.IsXLineSurjective` holds iff
every `F`-rational point of `E.quadraticTwist L` is `2`-torsion. -/
theorem isXLineSurjective_iff_forall_two_smul_quadraticTwist_eq_zero [DecidableEq F] [Finite F]
    [E.IsElliptic] [Algebra.IsSeparable F L] :
    E.IsXLineSurjective ↔ ∀ R : (E.quadraticTwist L).toAffine.Point, 2 • R = 0 := by
  rw [← E.pointCount_add_card_twoTorsion_eq_iff_isXLineSurjective]
  have hsum := E.pointCount_quadraticTwist_add_pointCount L
  have h2card : Nat.card (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker =
      Nat.card (nsmulAddMonoidHom (α := (E.quadraticTwist L).toAffine.Point) 2).ker :=
    Nat.card_congr (E.twoTorsionQuadraticTwistAddEquiv L).symm.toEquiv
  have hpt : (E.quadraticTwist L).pointCount = Nat.card (E.quadraticTwist L).toAffine.Point :=
    (E.quadraticTwist L).pointCount_eq_card_point
  have : Finite {xy : F × F // (E.quadraticTwist L).toAffine.Equation xy.1 xy.2} := inferInstance
  have : Finite (WithZero {xy : F × F // (E.quadraticTwist L).toAffine.Equation xy.1 xy.2}) :=
    inferInstanceAs (Finite (Option _))
  have : Finite (E.quadraticTwist L).toAffine.Point :=
    Finite.of_equiv _ (E.quadraticTwist L).toAffine.pointEquiv.symm
  have : Fintype (E.quadraticTwist L).toAffine.Point := Fintype.ofFinite _
  set K := (nsmulAddMonoidHom (α := (E.quadraticTwist L).toAffine.Point) 2).ker
  have : Fintype K := Fintype.ofFinite _
  have hcard_K : Nat.card K = Fintype.card K := Nat.card_eq_fintype_card
  have hcard_P : Nat.card (E.quadraticTwist L).toAffine.Point =
      Fintype.card (E.quadraticTwist L).toAffine.Point := Nat.card_eq_fintype_card
  rw [show E.pointCount + Nat.card (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker =
      2 * (Nat.card F + 1) ↔ Fintype.card K = Fintype.card (E.quadraticTwist L).toAffine.Point by
    omega]
  constructor
  · intro heq R
    have hbij : Function.Bijective (Subtype.val : K → (E.quadraticTwist L).toAffine.Point) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, heq⟩
    obtain ⟨⟨R', hR'⟩, rfl⟩ := hbij.2 R
    exact hR'
  · intro hall
    exact Fintype.card_congr (Equiv.ofBijective (Subtype.val : K → _)
      ⟨Subtype.val_injective, fun R ↦ ⟨⟨R, hall R⟩, rfl⟩⟩)

/-- **Anti-fixed descent theorem under `x`-line surjectivity**: over a finite field `F` (in any
characteristic), if `E.IsXLineSurjective`, `σ : L ≃ₐ[F] L` is nontrivial, and `Q ∈ E(L)` satisfies
`σ(Q) = -Q`, then `2 • Q = 0`, `σ(Q) = Q`, and `Q` descends to an `F`-point `P ∈ E(F)`. -/
theorem map_eq_self_of_map_eq_neg_of_isXLineSurjective [Finite F] [E.IsElliptic] [DecidableEq L]
    (hsurj : E.IsXLineSurjective) {σ : L ≃ₐ[F] L} (hσ : σ ≠ 1)
    {Q : (E.baseChange L).toAffine.Point} (hQ : Affine.Point.map σ.toAlgHom Q = -Q) :
    2 • Q = 0 ∧ Affine.Point.map σ.toAlgHom Q = Q ∧
      ∃ P : E.toAffine.Point, E.toAffine.pointMap L P = Q := by
  have : DecidableEq F := Classical.decEq F
  have : IsGalois F L := Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one F L hσ
  have : Algebra.IsSeparable F L := IsGalois.to_isSeparable
  set P_L := (E.quadraticTwistPointEquiv L L).symm Q
  have hfixPL : Affine.Point.map σ.toAlgHom P_L = P_L := by
    apply (E.quadraticTwistPointEquiv L L).injective
    have hanti :=
      E.quadraticTwistPointEquiv_map_eq_neg_map_of_not_fixed L L (not_fixed_of_ne_one L hσ) P_L
    rw [hanti, AddEquiv.apply_symm_apply, hQ, neg_neg]
  obtain ⟨R, hR⟩ := exists_pointMap_eq_of_map_eq L (E.quadraticTwist L) hσ hfixPL
  have h2R : (2 : ℕ) • R = 0 :=
    (E.isXLineSurjective_iff_forall_two_smul_quadraticTwist_eq_zero L).mp hsurj R
  have h2PL : (2 : ℕ) • P_L = 0 := by
    rw [← hR, ← pointMap_nsmul L (E.quadraticTwist L) 2 R, h2R, map_zero]
  have h2Q : (2 : ℕ) • Q = 0 := by
    rw [← (E.quadraticTwistPointEquiv L L).apply_symm_apply Q, ← map_nsmul]
    change (E.quadraticTwistPointEquiv L L) ((2 : ℕ) • P_L) = 0
    rw [h2PL, map_zero]
  have hfixQ : Affine.Point.map σ.toAlgHom Q = Q := by
    rw [hQ]; exact neg_eq_iff_add_eq_zero.mpr (by rwa [← two_nsmul])
  obtain ⟨P, hP⟩ := exists_pointMap_eq_of_map_eq L E hσ hfixQ
  exact ⟨h2Q, hfixQ, P, hP⟩

/-- Companion to `map_eq_self_of_map_eq_neg_of_isXLineSurjective` using `Affine.Point.map
(Algebra.ofId F L)` directly on `(E.baseChange F).toAffine.Point`. -/
theorem exists_map_ofId_eq_of_map_eq_neg_of_isXLineSurjective [DecidableEq F] [Finite F]
    [E.IsElliptic] [DecidableEq L] (hsurj : E.IsXLineSurjective) {σ : L ≃ₐ[F] L} (hσ : σ ≠ 1)
    {Q : (E.baseChange L).toAffine.Point} (hQ : Affine.Point.map σ.toAlgHom Q = -Q) :
    ∃ P : (E.baseChange F).toAffine.Point,
      Affine.Point.map (W' := E.toAffine) (Algebra.ofId F L) P = Q :=
  Affine.Point.exists_baseChange_eq_of_map_eq (W := E) L hσ
    (E.map_eq_self_of_map_eq_neg_of_isXLineSurjective L hsurj hσ hQ).2.1

end QuadraticTwistTwoTorsion

/-! ### Section 4: `HasPotentialGoodReduction` valuation bridges -/

section PotentialGoodReductionBridges

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

/-- Over a DVR `R` with fraction field `K`, `v(j) ≤ 1` at `maximalIdeal R` iff `j` is integral. -/
theorem valuation_j_le_one_iff_isInteger_j (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ((maximalIdeal R).valuation K) W.j ≤ 1 ↔ IsLocalization.IsInteger R W.j :=
  ⟨IsDiscreteValuationRing.exists_lift_of_le_one, fun ⟨r, hr⟩ ↦ hr ▸ valuation_le_one _ r⟩

section SameUniverse

universe u

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]

/-- An elliptic curve lacks potential good reduction over `R` iff its `j`-invariant is not
integral over `R`. -/
theorem not_hasPotentialGoodReduction_iff_not_isInteger_j {W : WeierstrassCurve K}
    [W.IsElliptic] :
    ¬ W.HasPotentialGoodReduction R ↔ ¬ IsLocalization.IsInteger R W.j :=
  not_congr (W.hasPotentialGoodReduction_iff_isInteger_j R)

/-- A curve lacking potential good reduction over `R` cannot have good reduction over `R`. -/
theorem not_hasGoodReduction_of_not_hasPotentialGoodReduction {W : WeierstrassCurve K}
    (h : ¬ W.HasPotentialGoodReduction R) : ¬ W.HasGoodReduction R :=
  fun hgood ↦ h (hgood.hasPotentialGoodReduction R)

/-- An elliptic curve has potential good reduction over `R` iff `v(j) ≤ 1` at `maximalIdeal R`. -/
theorem valuation_j_le_one_iff_hasPotentialGoodReduction {W : WeierstrassCurve K}
    [W.IsElliptic] :
    ((maximalIdeal R).valuation K) W.j ≤ 1 ↔ W.HasPotentialGoodReduction R :=
  (valuation_j_le_one_iff_isInteger_j R W).trans
    (W.hasPotentialGoodReduction_iff_isInteger_j R).symm

/-- An elliptic curve lacks potential good reduction over `R` iff `1 < v(j)` at
`maximalIdeal R`. -/
theorem one_lt_valuation_j_iff_not_hasPotentialGoodReduction {W : WeierstrassCurve K}
    [W.IsElliptic] :
    1 < ((maximalIdeal R).valuation K) W.j ↔ ¬ W.HasPotentialGoodReduction R := by
  rw [← not_le, valuation_j_le_one_iff_hasPotentialGoodReduction]

/-- If `1 < v(j)` at `maximalIdeal R`, then `W` does not have good reduction over `R`. -/
theorem not_hasGoodReduction_of_one_lt_valuation_j {W : WeierstrassCurve K} [W.IsElliptic]
    (hj : 1 < ((maximalIdeal R).valuation K) W.j) : ¬ W.HasGoodReduction R :=
  not_hasGoodReduction_of_not_hasPotentialGoodReduction R
    ((one_lt_valuation_j_iff_not_hasPotentialGoodReduction R).mp hj)

end SameUniverse

end PotentialGoodReductionBridges

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- Positive `x`-line surjectivity witness in char `2`: $y^2 + y = x^3 - x^2$ over `ZMod 2`. -/
def charTwoSurjectiveCurve : WeierstrassCurve (ZMod 2) := ⟨0, -1, 1, 0, 0⟩

theorem charTwoSurjectiveCurve_def :
    charTwoSurjectiveCurve = (⟨0, -1, 1, 0, 0⟩ : WeierstrassCurve (ZMod 2)) := (rfl)

@[simp, grind =]
theorem Δ_charTwoSurjectiveCurve : charTwoSurjectiveCurve.Δ = 1 := by
  simp only [charTwoSurjectiveCurve, Δ, b₂, b₄, b₆, b₈]; decide

/-- `charTwoSurjectiveCurve` is elliptic over `ZMod 2`. -/
instance isElliptic_charTwoSurjectiveCurve : charTwoSurjectiveCurve.IsElliptic := by
  rw [isElliptic_iff, Δ_charTwoSurjectiveCurve]; exact isUnit_one

/-- `y² + y = x³ - x²` over `ZMod 2` is `x`-line surjective. -/
theorem isXLineSurjective_charTwoSurjectiveCurve : charTwoSurjectiveCurve.IsXLineSurjective := by
  rw [isXLineSurjective_iff]; intro x; refine ⟨0, ?_⟩; fin_cases x <;> decide

/-- Over `ZMod 2`, `charTwoSurjectiveCurve` has `pointCount = 5`. -/
theorem pointCount_charTwoSurjectiveCurve : charTwoSurjectiveCurve.pointCount = 5 := by
  rw [pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight
    (q := fun p : ZMod 2 × ZMod 2 ↦ p.2 ^ 2 + p.2 = p.1 ^ 3 - p.1 ^ 2) fun p ↦ by
      rw [Affine.equation_iff]; simp only [charTwoSurjectiveCurve]
      constructor <;> intro h <;> linear_combination h), Nat.card_eq_fintype_card]
  decide

/-- Negative `x`-line surjectivity witness in char `2`:
$y^2 + x y = x^3 - x^2 - 2 x - 1$ over `ZMod 2`. -/
def charTwoNonSurjectiveCurve : WeierstrassCurve (ZMod 2) := ⟨1, -1, 0, -2, -1⟩

theorem charTwoNonSurjectiveCurve_def :
    charTwoNonSurjectiveCurve = (⟨1, -1, 0, -2, -1⟩ : WeierstrassCurve (ZMod 2)) := (rfl)

@[simp, grind =]
theorem Δ_charTwoNonSurjectiveCurve : charTwoNonSurjectiveCurve.Δ = 1 := by
  simp only [charTwoNonSurjectiveCurve, Δ, b₂, b₄, b₆, b₈]; decide

/-- `charTwoNonSurjectiveCurve` is elliptic over `ZMod 2`. -/
instance isElliptic_charTwoNonSurjectiveCurve : charTwoNonSurjectiveCurve.IsElliptic := by
  rw [isElliptic_iff, Δ_charTwoNonSurjectiveCurve]; exact isUnit_one

/-- `y² + xy = x³ - x² - 2x - 1` over `ZMod 2` is not `x`-line surjective (no root at `x = 1`). -/
theorem not_isXLineSurjective_charTwoNonSurjectiveCurve :
    ¬ charTwoNonSurjectiveCurve.IsXLineSurjective := by
  rw [isXLineSurjective_iff]; intro h; obtain ⟨y, hy⟩ := h 1; fin_cases y <;> revert hy <;> decide

/-- Over `ZMod 2`, `charTwoNonSurjectiveCurve` has `pointCount = 2`. -/
theorem pointCount_charTwoNonSurjectiveCurve : charTwoNonSurjectiveCurve.pointCount = 2 := by
  rw [pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight
    (q := fun p : ZMod 2 × ZMod 2 ↦ p.2 ^ 2 + p.1 * p.2 = p.1 ^ 3 - p.1 ^ 2 - 2 * p.1 - 1)
    fun p ↦ by
      rw [Affine.equation_iff]; simp only [charTwoNonSurjectiveCurve]
      constructor <;> intro h <;> linear_combination h), Nat.card_eq_fintype_card]
  decide

/-- Positive `x`-line surjectivity witness in char `3`: `TauCeti.CurveX3SubX.curve (ZMod 3)`
($y^2 = x^3 - x$) is `x`-line surjective. -/
theorem isXLineSurjective_curveX3SubX_zmod3 :
    (TauCeti.CurveX3SubX.curve (ZMod 3)).IsXLineSurjective := by
  rw [isXLineSurjective_def]; intro x; refine ⟨0, ?_⟩
  rw [TauCeti.CurveX3SubX.equation_iff]; fin_cases x <;> decide

/-- Negative `x`-line surjectivity witness in char `3`: $y^2 = x^3 + x$ over `ZMod 3`. -/
def charThreeNonSurjectiveCurve : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, 1, 0⟩

theorem charThreeNonSurjectiveCurve_def :
    charThreeNonSurjectiveCurve = (⟨0, 0, 0, 1, 0⟩ : WeierstrassCurve (ZMod 3)) := (rfl)

@[simp, grind =]
theorem Δ_charThreeNonSurjectiveCurve : charThreeNonSurjectiveCurve.Δ = 2 := by
  simp only [charThreeNonSurjectiveCurve, Δ, b₂, b₄, b₆, b₈]; decide

/-- `charThreeNonSurjectiveCurve` is elliptic over `ZMod 3`. -/
instance isElliptic_charThreeNonSurjectiveCurve : charThreeNonSurjectiveCurve.IsElliptic := by
  rw [isElliptic_iff, Δ_charThreeNonSurjectiveCurve]; decide

/-- `y² = x³ + x` over `ZMod 3` is not `x`-line surjective (at `x = 1`, `y² = 2` has no root). -/
theorem not_isXLineSurjective_charThreeNonSurjectiveCurve :
    ¬ charThreeNonSurjectiveCurve.IsXLineSurjective := by
  rw [isXLineSurjective_iff]; intro h; obtain ⟨y, hy⟩ := h 1; fin_cases y <;> revert hy <;> decide

end Witnesses

end WeierstrassCurve

namespace AddMonoidHom

section Witnesses

/-- Non-surjectivity witness for `AddMonoidHom.twistSumHom`: on `ℤ × ℤ` with the coordinate-swap
involution `(a, b) ↦ (b, a)`, `(1, 0)` does not lie in the range of `twistSumHom`. -/
theorem not_surjective_twistSumHom_swap_int :
    ¬ Function.Surjective
      (twistSumHom
        ({ toFun := fun p : ℤ × ℤ ↦ (p.2, p.1)
           map_zero' := rfl
           map_add' := fun _ _ ↦ rfl } : ℤ × ℤ →+ ℤ × ℤ)) := by
  intro hsurj
  obtain ⟨⟨⟨⟨a₁, a₂⟩, ha⟩, ⟨⟨b₁, b₂⟩, hb⟩⟩, heq⟩ := hsurj (1, 0)
  rw [mem_fixedAddSubgroup_iff] at ha
  rw [mem_antiFixedAddSubgroup_iff] at hb
  change (a₁ + b₁, a₂ + b₂) = (1, 0) at heq
  have ha' : a₂ = a₁ := congrArg Prod.fst ha
  have hb' : b₂ = -b₁ := congrArg Prod.fst hb
  have h1 : a₁ + b₁ = 1 := congrArg Prod.fst heq
  have h2 : a₂ + b₂ = 0 := congrArg Prod.snd heq
  omega

/-- Surjectivity witness for `AddMonoidHom.twistSumHom`: on `ZMod 2` with the identity involution,
`twistSumHom` is surjective. -/
theorem surjective_twistSumHom_id_zmod2 :
    Function.Surjective (twistSumHom (AddMonoidHom.id (ZMod 2))) :=
  fun x ↦ ⟨(⟨x, by simp⟩, ⟨0, by simp⟩), add_zero x⟩

/-- Positive membership witness for `AddMonoidHom.cuspCongruenceSubgroup`: modulo `2`, `2 : ℤ` is
congruent to `0 ∈ ⊥`. -/
theorem two_mem_cuspCongruenceSubgroup_bot_zmod2 :
    (2 : ℤ) ∈ (Int.castAddHom (ZMod 2)).cuspCongruenceSubgroup ⊥ := by
  rw [mem_cuspCongruenceSubgroup_iff]
  exact ⟨0, AddSubgroup.zero_mem _, by decide⟩

/-- Negative membership witness for `AddMonoidHom.cuspCongruenceSubgroup`: on `ZMod 2`, `1` is not
in `(AddMonoidHom.id (ZMod 2)).cuspCongruenceSubgroup ⊥`. -/
theorem one_notMem_cuspCongruenceSubgroup_bot_zmod2 :
    (1 : ZMod 2) ∉ (AddMonoidHom.id (ZMod 2)).cuspCongruenceSubgroup ⊥ :=
  not_mem_cuspCongruenceSubgroup_of_injOn (TSub := ⊤) (AddMonoidHom.id (ZMod 2))
    bot_le (fun _ _ _ _ h ↦ h) (AddSubgroup.mem_top 1) (by rw [AddSubgroup.mem_bot]; decide)

end Witnesses

end AddMonoidHom

end
