module

public import PaperLib.AlgebraicTopology.ToricTopology.RationalTorusEulerLoc.BorelTateLocalization
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Circle Component Submodules, Idempotent Decomposition, and Baer Extension

This module constructs the idempotent component decomposition of `ℰ_1`-torsion modules over
`CircleBorelProduct = ∏_{n ≥ 1} ℚ[c_n]`, equips each `n`-th component `e_n M` with its
canonical `ℚ[c_n]`-module structure, proves Baer's criterion for `X`-torsion `X`-divisible
`ℚ[X]`-modules, and proves submodule extension for componentwise `c_n`-divisible `ℰ_1`-torsion
`𝒪_ℱ`-modules.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.circleComponentSubmodule`: idempotent `n`-th
  component `e_n M` of an `𝒪_ℱ`-module.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.circleComponentPolyModule`: canonical
  `ℚ[c_n]`-module structure on `e_n M`.

## Main results

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.circleTorsion_finite_idempotent_sum`: every
  element of
  an `ℰ_1`-torsion `𝒪_ℱ`-module decomposes as a finite sum of idempotent components.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.circleTorsion_submodule_extend`: extending
  `𝒪_ℱ`-linear maps into componentwise `c_n`-divisible `ℰ_1`-torsion modules across inclusions
  with `ℰ_1`-torsion cokernel.

## References

- J. P. C. Greenlees, *Rational `S¹`-equivariant stable homotopy theory*, Mem. Amer. Math. Soc.
  138 (1999), no. 661.
-/

namespace PaperLib.AlgebraicTopology.GreenleesRationalTorus

universe u

public section

/-- Every element of an `ℰ_1`-torsion `𝒪_ℱ`-module decomposes as a finite sum `∑ n ∈ F, e_n x`. -/
theorem circleTorsion_finite_idempotent_sum {T : Type u} [AddCommGroup T]
    [Module CircleBorelProduct T] (hT : ∀ x : T, ∃ s ∈ circleEulerSubmonoid, s • x = 0)
    (x : T) : ∃ F : Finset ℕ+, x = ∑ n ∈ F, circleIdempotent n • x := by
  obtain ⟨s, hs, hsx⟩ := hT x
  have hfin := (circleEulerSubmonoid_monomial_and_finiteSupport hs).2.1
  let F : Finset ℕ+ := hfin.toFinset
  refine ⟨F, ?_⟩
  let eF : CircleBorelProduct := ∑ n ∈ F, circleIdempotent n
  have h1 : (1 - eF) * s = 1 - eF := by
    funext m
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, eF, Finset.sum_apply]
    by_cases hm : m ∈ F
    · have hsum : (∑ n ∈ F, circleIdempotent n m) = 1 := by
        rw [Finset.sum_eq_single m (fun b _ hbm ↦ circleIdempotent_ne (Ne.symm hbm))
          (fun h ↦ absurd hm h), circleIdempotent_self]
      simp [hsum]
    · have hsum : (∑ n ∈ F, circleIdempotent n m) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ circleIdempotent_ne (fun hmb ↦ hm (hmb ▸ hb))
      have hsm : s m = 1 := by
        by_contra hne
        exact hm (hfin.mem_toFinset.mpr hne)
      simp [hsum, hsm]
  have hkill : (1 - eF) • x = 0 := by
    rw [← h1, mul_smul, hsx, smul_zero]
  have heq : x = eF • x := by
    have := sub_eq_zero.mp (by simpa [sub_smul] using hkill)
    exact this
  simpa [eF, Finset.sum_smul] using heq

/-- The `n`-th idempotent component submodule `e_n M ⊆ M` of an `𝒪_ℱ`-module `M`. -/
def circleComponentSubmodule (n : ℕ+) (M : Type u) [AddCommGroup M]
    [Module CircleBorelProduct M] : Submodule CircleBorelProduct M where
  carrier := { x : M | circleIdempotent n • x = x }
  add_mem' := fun {a b} ha hb ↦ by
    change circleIdempotent n • (a + b) = a + b
    rw [smul_add, ha, hb]
  zero_mem' := smul_zero _
  smul_mem' := fun r {x} hx ↦ by
    change circleIdempotent n • (r • x) = r • x
    rw [smul_comm, hx]

@[simp] theorem mem_circleComponentSubmodule_iff (n : ℕ+) {M : Type u} [AddCommGroup M]
    [Module CircleBorelProduct M] {x : M} :
    x ∈ circleComponentSubmodule n M ↔ circleIdempotent n • x = x := by rfl

/-- `Polynomial ℚ`-module structure on `circleComponentSubmodule n M`. -/
@[instance_reducible]
noncomputable def circleComponentPolyModule (n : ℕ+) (M : Type u) [AddCommGroup M]
    [Module CircleBorelProduct M] : Module (Polynomial ℚ) (circleComponentSubmodule n M) where
  smul p x := ⟨(fun m : ℕ+ ↦ if m = n then p else 0) • x.1, by
    change circleIdempotent n • ((fun m : ℕ+ ↦ if m = n then p else 0) • x.1) = _
    rw [← mul_smul]
    congr 1; funext m; by_cases hm : m = n
    · subst hm; simp [circleIdempotent_self]
    · simp [hm]⟩
  one_smul x := Subtype.ext (by
    have h1 : (fun m : ℕ+ ↦ if m = n then (1 : Polynomial ℚ) else 0) = circleIdempotent n := by
      funext m; by_cases hm : m = n
      · subst hm; simp [circleIdempotent_self]
      · simp [hm]
    change (fun m : ℕ+ ↦ if m = n then (1 : Polynomial ℚ) else 0) • x.1 = x.1
    rw [h1, x.2])
  mul_smul p q x := Subtype.ext (by
    change (fun m : ℕ+ ↦ if m = n then p * q else 0) • x.1 =
      (fun m : ℕ+ ↦ if m = n then p else 0) • ((fun m : ℕ+ ↦ if m = n then q else 0) • x.1)
    rw [← mul_smul]
    congr 1; funext m; by_cases hm : m = n <;> simp [hm])
  smul_zero p := Subtype.ext (smul_zero _)
  smul_add p x y := Subtype.ext (smul_add _ _ _)
  add_smul p q x := Subtype.ext (by
    change (fun m : ℕ+ ↦ if m = n then p + q else 0) • x.1 =
      (fun m : ℕ+ ↦ if m = n then p else 0) • x.1 +
        (fun m : ℕ+ ↦ if m = n then q else 0) • x.1
    rw [← add_smul]
    congr 1; funext m; by_cases hm : m = n <;> simp [hm])
  zero_smul x := Subtype.ext (by
    change (fun m : ℕ+ ↦ if m = n then (0 : Polynomial ℚ) else 0) • x.1 = 0
    have h0 : (fun m : ℕ+ ↦ if m = n then (0 : Polynomial ℚ) else 0) =
        (0 : CircleBorelProduct) := by funext m; simp
    rw [h0, zero_smul])

/-- Evaluation of the canonical `ℚ[c_n]` scalar action on `circleComponentSubmodule n M`. -/
theorem circleComponentPolyModule_smul_val (n : ℕ+) {M : Type u} [AddCommGroup M]
    [Module CircleBorelProduct M] (p : Polynomial ℚ) (x : circleComponentSubmodule n M) :
    (let _ := circleComponentPolyModule n M; p • x : circleComponentSubmodule n M).1 =
      (fun m : ℕ+ ↦ if m = n then p else 0) • x.1 := by rfl

private theorem poly_baer_of_X_torsion_and_divisible (Q : Type u) [AddCommGroup Q]
    [Module (Polynomial ℚ) Q]
    (htor : ∀ x : Q, ∃ m : ℕ, (Polynomial.X ^ m : Polynomial ℚ) • x = 0)
    (hdiv : ∀ x : Q, ∃ y : Q, (Polynomial.X : Polynomial ℚ) • y = x) :
    Module.Injective (Polynomial ℚ) Q := by
  have hall : ∀ (p : Polynomial ℚ), p ≠ 0 → ∀ x : Q, ∃ y : Q, p • y = x := by
    intro p
    induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
    | _ d ih =>
      intro hp x
      by_cases hX : Polynomial.X ∣ p
      · obtain ⟨q, rfl⟩ := hX
        have hq0 : q ≠ 0 := right_ne_zero_of_mul hp
        have hdeg : q.natDegree < d := by
          rw [← hn, Polynomial.natDegree_X_mul hq0]
          exact Nat.lt_succ_self _
        obtain ⟨z, hz⟩ := hdiv x
        obtain ⟨y, hy⟩ := ih q.natDegree hdeg q rfl hq0 z
        exact ⟨y, by rw [mul_smul, hy, hz]⟩
      · have heval : p.eval 0 ≠ 0 :=
          fun h0 ↦ hX (by simpa using Polynomial.dvd_iff_isRoot.mpr h0)
        have hcop : IsCoprime p Polynomial.X := by
          let c : ℚ := (p.eval 0)⁻¹
          have hdecomp : Polynomial.X * p.divX + Polynomial.C (p.eval 0) = p := by
            rw [← Polynomial.coeff_zero_eq_eval_zero]
            exact Polynomial.X_mul_divX_add p
          refine ⟨Polynomial.C c, -Polynomial.C c * p.divX, ?_⟩
          calc Polynomial.C c * p + -Polynomial.C c * p.divX * Polynomial.X
              = Polynomial.C c * (p - Polynomial.X * p.divX) := by ring
            _ = Polynomial.C c * Polynomial.C (p.eval 0) := by
                rw [sub_eq_iff_eq_add.mpr (by rw [add_comm, hdecomp])]
            _ = Polynomial.C (c * p.eval 0) := (map_mul Polynomial.C c (p.eval 0)).symm
            _ = 1 := by simp [c, inv_mul_cancel₀ heval]
        obtain ⟨m, hm⟩ := htor x
        obtain ⟨a, b, hab⟩ := hcop.pow_right (n := m)
        refine ⟨a • x, ?_⟩
        rw [← mul_smul, mul_comm p a]
        have h2 := congrArg (· • x) hab
        simp only [add_smul, one_smul, mul_smul, hm, smul_zero, add_zero] at h2
        simpa [mul_smul] using h2
  apply Module.Baer.injective
  intro I g
  obtain ⟨p, hp⟩ := IsPrincipalIdealRing.principal I
  by_cases hp0 : p = 0
  · refine ⟨0, fun a ha ↦ ?_⟩
    have ha0 : a = 0 := by
      rw [hp, hp0, Submodule.span_singleton_eq_bot.mpr rfl] at ha
      exact ha
    have hsub : (⟨a, ha⟩ : I) = 0 := Subtype.ext ha0
    rw [hsub, map_zero, LinearMap.zero_apply]
  · have hpI : p ∈ I := hp ▸ Ideal.subset_span (Set.mem_singleton p)
    obtain ⟨y, hy⟩ := hall p hp0 (g ⟨p, hpI⟩)
    refine ⟨LinearMap.toSpanSingleton (Polynomial ℚ) Q y, fun a ha ↦ ?_⟩
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hp ▸ ha)
    have h1 : (⟨a, ha⟩ : I) = r • (⟨p, hpI⟩ : I) :=
      Subtype.ext (by change a = r * p; rw [hr, mul_comm])
    rw [h1, map_smul, ← hy, LinearMap.toSpanSingleton_apply, ← mul_smul, mul_comm r p, ← hr]

private theorem circleComponent_poly_extend (E : Type u) [AddCommGroup E]
    [Module CircleBorelProduct E]
    (hE_tor : ∀ x : E, ∃ s ∈ circleEulerSubmonoid, s • x = 0)
    (hE_div : ∀ (n : ℕ+) (x : E), circleIdempotent n • x = x →
      ∃ y : E, circleIdempotent n • y = y ∧ circleRepEulerClass n • y = x)
    {M Y : Type u} [AddCommGroup M] [Module CircleBorelProduct M]
    [AddCommGroup Y] [Module CircleBorelProduct Y]
    (iM : M →ₗ[CircleBorelProduct] Y) (hiM : Function.Injective iM)
    (fM : M →ₗ[CircleBorelProduct] E) (n : ℕ+) :
    ∃ gn : circleComponentSubmodule n Y →ₗ[CircleBorelProduct] circleComponentSubmodule n E,
      ∀ z : M, gn ⟨circleIdempotent n • iM z, by
        change circleIdempotent n • (circleIdempotent n • iM z) = _
        rw [← mul_smul, circleIdempotent_mul_self]⟩ =
      ⟨circleIdempotent n • fM z, by
        change circleIdempotent n • (circleIdempotent n • fM z) = _
        rw [← mul_smul, circleIdempotent_mul_self]⟩ := by
  let _ : Module (Polynomial ℚ) (circleComponentSubmodule n E) := circleComponentPolyModule n E
  let _ : Module (Polynomial ℚ) (circleComponentSubmodule n M) := circleComponentPolyModule n M
  let _ : Module (Polynomial ℚ) (circleComponentSubmodule n Y) := circleComponentPolyModule n Y
  have hEn_tor : ∀ x : circleComponentSubmodule n E,
      ∃ m : ℕ, (Polynomial.X ^ m : Polynomial ℚ) • x = 0 := fun x ↦ by
    obtain ⟨s, hs, hsx⟩ := hE_tor x.1
    obtain ⟨k, hk⟩ := (circleEulerSubmonoid_monomial_and_finiteSupport hs).1 n
    refine ⟨k, Subtype.ext ?_⟩
    change (fun m : ℕ+ ↦ if m = n then Polynomial.X ^ k else 0) • x.1 = 0
    have heq : (fun m : ℕ+ ↦ if m = n then Polynomial.X ^ k else 0) =
      s * circleIdempotent n := by
      funext m; by_cases hm : m = n
      · subst hm; simp [circleIdempotent_self, hk]
      · simp [hm]
    rw [heq, mul_smul, x.2, hsx]
  have hEn_div : ∀ x : circleComponentSubmodule n E,
      ∃ y : circleComponentSubmodule n E, (Polynomial.X : Polynomial ℚ) • y = x := fun x ↦ by
    obtain ⟨y, hy_idem, hy_eq⟩ := hE_div n x.1 x.2
    refine ⟨⟨y, hy_idem⟩, Subtype.ext ?_⟩
    change (fun m : ℕ+ ↦ if m = n then Polynomial.X else 0) • y = x.1
    have heq : (fun m : ℕ+ ↦ if m = n then Polynomial.X else 0) =
        circleRepEulerClass n * circleIdempotent n := by
      funext m; by_cases hm : m = n
      · subst hm; simp [circleRepEulerClass_apply, circleIdempotent_self]
      · simp [hm]
    rw [heq, mul_smul, hy_idem, hy_eq]
  have _ : Module.Injective (Polynomial ℚ) (circleComponentSubmodule n E) :=
    poly_baer_of_X_torsion_and_divisible _ hEn_tor hEn_div
  let incl : circleComponentSubmodule n M →ₗ[Polynomial ℚ] circleComponentSubmodule n Y :=
    { toFun := fun z ↦ ⟨iM z.1, by
        change circleIdempotent n • iM z.1 = iM z.1
        rw [← map_smul, z.2]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add iM _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul iM _ _) }
  have hincl : Function.Injective incl := fun a b h ↦
    Subtype.ext (hiM (congrArg (fun z : circleComponentSubmodule n Y ↦ z.1) h))
  let fMn : circleComponentSubmodule n M →ₗ[Polynomial ℚ] circleComponentSubmodule n E :=
    { toFun := fun z ↦ ⟨fM z.1, by
        change circleIdempotent n • fM z.1 = fM z.1
        rw [← map_smul, z.2]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add fM _ _)
      map_smul' := fun _ z ↦ Subtype.ext (map_smul fM _ z.1) }
  obtain ⟨gnPoly, hgnPoly⟩ := Module.Injective.out incl hincl fMn
  let gn : circleComponentSubmodule n Y →ₗ[CircleBorelProduct] circleComponentSubmodule n E :=
    { toFun := gnPoly
      map_add' := gnPoly.map_add'
      map_smul' := fun r y ↦ by
        have hr : r • y = (r n) • y := Subtype.ext (by
          change r • y.1 = (fun m : ℕ+ ↦ if m = n then r n else 0) • y.1
          have h1 : (fun m : ℕ+ ↦ if m = n then r n else 0) = r * circleIdempotent n := by
            funext m; by_cases hm : m = n
            · subst hm; simp [circleIdempotent_self]
            · simp [hm]
          rw [h1, mul_smul, y.2])
        have hrE : r • gnPoly y = (r n) • gnPoly y := Subtype.ext (by
          change r • (gnPoly y).1 = (fun m : ℕ+ ↦ if m = n then r n else 0) • (gnPoly y).1
          have h1 : (fun m : ℕ+ ↦ if m = n then r n else 0) = r * circleIdempotent n := by
            funext m; by_cases hm : m = n
            · subst hm; simp [circleIdempotent_self]
            · simp [hm]
          rw [h1, mul_smul, (gnPoly y).2])
        rw [hr, map_smul, ← hrE]; rfl }
  refine ⟨gn, fun z ↦ ?_⟩
  let zm : circleComponentSubmodule n M := ⟨circleIdempotent n • z, by
    change circleIdempotent n • (circleIdempotent n • z) = _
    rw [← mul_smul, circleIdempotent_mul_self]⟩
  have h := hgnPoly zm
  change gn (incl zm) = fMn zm at h
  simpa [incl, fMn, zm, map_smul] using h

/-- Extending an `𝒪_ℱ`-linear map into a componentwise `c_n`-divisible `ℰ_1`-torsion module
across any submodule inclusion with `ℰ_1`-torsion cokernel. -/
theorem circleTorsion_submodule_extend (E : Type u) [AddCommGroup E]
    [Module CircleBorelProduct E]
    (hE_tor : ∀ x : E, ∃ s ∈ circleEulerSubmonoid, s • x = 0)
    (hE_div : ∀ (n : ℕ+) (x : E), circleIdempotent n • x = x →
      ∃ y : E, circleIdempotent n • y = y ∧ circleRepEulerClass n • y = x)
    {Y : Type u} [AddCommGroup Y] [Module CircleBorelProduct Y]
    (M : Submodule CircleBorelProduct Y) (fM : M →ₗ[CircleBorelProduct] E)
    (hYM_tor : ∀ y : Y, ∃ s ∈ circleEulerSubmonoid, s • y ∈ M) :
    ∃ g : Y →ₗ[CircleBorelProduct] E, ∀ z : M, g z.1 = fM z := by
  choose gn hgn using circleComponent_poly_extend E hE_tor hE_div M.subtype Subtype.val_injective fM
  let gComp : ∀ n : ℕ+, Y →ₗ[CircleBorelProduct] E := fun n ↦
    { toFun := fun y ↦ (gn n ⟨circleIdempotent n • y, by
        change circleIdempotent n • (circleIdempotent n • y) = _
        rw [← mul_smul, circleIdempotent_mul_self]⟩).1
      map_add' := fun y₁ y₂ ↦ by
        have h1 : (⟨circleIdempotent n • (y₁ + y₂), by
            change circleIdempotent n • (circleIdempotent n • (y₁ + y₂)) = _
            rw [← mul_smul, circleIdempotent_mul_self]⟩ : circleComponentSubmodule n Y) =
            ⟨circleIdempotent n • y₁, by
              change circleIdempotent n • (circleIdempotent n • y₁) = _
              rw [← mul_smul, circleIdempotent_mul_self]⟩ +
            ⟨circleIdempotent n • y₂, by
              change circleIdempotent n • (circleIdempotent n • y₂) = _
              rw [← mul_smul, circleIdempotent_mul_self]⟩ := Subtype.ext (smul_add _ _ _)
        exact congrArg Subtype.val ((congrArg (gn n) h1).trans (map_add (gn n) _ _))
      map_smul' := fun r y ↦ by
        have h1 : (⟨circleIdempotent n • (r • y), by
            change circleIdempotent n • (circleIdempotent n • (r • y)) = _
            rw [← mul_smul, circleIdempotent_mul_self]⟩ : circleComponentSubmodule n Y) =
            r • ⟨circleIdempotent n • y, by
              change circleIdempotent n • (circleIdempotent n • y) = _
              rw [← mul_smul, circleIdempotent_mul_self]⟩ := Subtype.ext (smul_comm _ _ _)
        exact congrArg Subtype.val ((congrArg (gn n) h1).trans (map_smul (gn n) r _)) }
  have hgComp_fM : ∀ (n : ℕ+) (z : M), gComp n z.1 = circleIdempotent n • fM z :=
    fun n z ↦ congrArg Subtype.val (hgn n z)
  have hgComp_fin : ∀ y : Y, { n : ℕ+ | gComp n y ≠ 0 }.Finite := fun y ↦ by
    obtain ⟨s, hs, hsy⟩ := hYM_tor y
    have hfinS := (circleEulerSubmonoid_monomial_and_finiteSupport hs).2.1
    obtain ⟨F, hF⟩ := circleTorsion_finite_idempotent_sum hE_tor (fM ⟨s • y, hsy⟩)
    refine (hfinS.union (Finset.finite_toSet F)).subset fun n hn ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, Finset.mem_coe] at hnot
    apply hn
    have hny : circleIdempotent n • y = circleIdempotent n • (s • y) := by
      rw [← mul_smul]; congr 1; funext m; by_cases hm : m = n
      · subst hm; simp [circleIdempotent_self, hnot.1]
      · simp [circleIdempotent_ne hm]
    have hgc : gComp n y = gComp n (s • y) := by
      change (gn n ⟨circleIdempotent n • y, _⟩).1 = (gn n ⟨circleIdempotent n • (s • y), _⟩).1
      congr 2; exact Subtype.ext hny
    rw [hgc, hgComp_fM n ⟨s • y, hsy⟩, hF, Finset.smul_sum]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have hnm : n ≠ m := fun heq ↦ hnot.2 (heq ▸ hm)
      rw [← mul_smul, circleIdempotent_mul_of_ne hnm, zero_smul]
  let gFun : Y → E := fun y ↦ ∑ n ∈ (hgComp_fin y).toFinset, gComp n y
  have hgFun_eq : ∀ (y : Y) (F : Finset ℕ+),
      (∀ n, gComp n y ≠ 0 → n ∈ F) → gFun y = ∑ n ∈ F, gComp n y := fun y F hF ↦
    Finset.sum_subset (fun n hn ↦ hF n ((hgComp_fin y).mem_toFinset.mp hn)) fun n _ hnot ↦ by
      by_contra hne; exact hnot ((hgComp_fin y).mem_toFinset.mpr hne)
  refine ⟨{
    toFun := gFun
    map_add' := fun y₁ y₂ ↦ by
      let F := (hgComp_fin y₁).toFinset ∪ (hgComp_fin y₂).toFinset
      rw [hgFun_eq (y₁ + y₂) F (fun n hn ↦ by
          by_contra hnot
          simp only [F, Finset.mem_union, not_or, Set.Finite.mem_toFinset,
            Set.mem_ofPred_eq, not_not] at hnot
          exact hn (by rw [map_add, hnot.1, hnot.2, add_zero])),
        hgFun_eq y₁ F (fun n hn ↦ Finset.mem_union_left _ ((hgComp_fin y₁).mem_toFinset.mpr hn)),
        hgFun_eq y₂ F (fun n hn ↦ Finset.mem_union_right _ ((hgComp_fin y₂).mem_toFinset.mpr hn)),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ map_add (gComp n) y₁ y₂
    map_smul' := fun r y ↦ by
      let F := (hgComp_fin y).toFinset
      rw [hgFun_eq (r • y) F (fun n hn ↦ by
          by_contra hnot
          have h0 : gComp n y = 0 := by
            by_contra hne; exact hnot ((hgComp_fin y).mem_toFinset.mpr hne)
          exact hn (by rw [map_smul, h0, smul_zero])), Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ map_smul (gComp n) r y }, fun z ↦ ?_⟩
  obtain ⟨F, hF⟩ := circleTorsion_finite_idempotent_sum hE_tor (fM z)
  have hgz : ∀ n : ℕ+, gComp n z.1 = circleIdempotent n • fM z := fun n ↦ hgComp_fM n z
  change gFun z.1 = fM z
  rw [hgFun_eq z.1 F (fun n hn ↦ by
    rw [hgz n] at hn; by_contra hnot; apply hn; rw [hF, Finset.smul_sum]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have hnm : n ≠ m := fun heq ↦ hnot (heq ▸ hm)
      rw [← mul_smul, circleIdempotent_mul_of_ne hnm, zero_smul])]
  exact (Finset.sum_congr rfl fun n _ ↦ hgz n).trans hF.symm

end

end PaperLib.AlgebraicTopology.GreenleesRationalTorus
