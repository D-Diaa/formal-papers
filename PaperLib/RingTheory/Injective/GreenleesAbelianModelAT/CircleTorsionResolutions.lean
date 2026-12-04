module

public import PaperLib.RingTheory.Injective.GreenleesAbelianModelAT.CircleTorsionInjectives
import PaperLib.RingTheory.Injective.GreenleesAbelianModelAT.CircleComponentBaer
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Module
import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# Length-`1` Injective Resolutions in the Circle Torsion-Splicing Category

This module proves that every object `X` in `CircleGreenleesModule` embeds into an injective
object `I₀ = f(X_V) ⊕ (J, 0, 0)` with componentwise `c_n`-divisible torsion cokernel `I₁`,
yielding a short exact sequence `0 → X → I₀ → I₁ → 0` with `I₀` and `I₁` injective.

All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.circleGreenlees_exists_shortExact_injective`:
  every object of `CircleGreenleesModule` admits a length-`1` injective resolution.

## References

- J. P. C. Greenlees, *Rational `S¹`-equivariant stable homotopy theory*, Mem. Amer. Math. Soc.
  138 (1999), no. 661.
-/

namespace PaperLib.AlgebraicTopology.GreenleesRationalTorus

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

public section

private theorem circleComponent_poly_envelope (K : Type) [AddCommGroup K]
    [Module CircleBorelProduct K] (hK_tor : ∀ x : K, ∃ s ∈ circleEulerSubmonoid, s • x = 0)
    (n : ℕ+) :
    ∃ (Jn : Type) (_ : AddCommGroup Jn) (_ : Module (Polynomial ℚ) Jn)
      (ιn : @LinearMap (Polynomial ℚ) (Polynomial ℚ) _ _ (RingHom.id _)
        (circleComponentSubmodule n K) Jn _ _ (circleComponentPolyModule n K) _),
      Function.Injective ιn ∧
      (∀ x : Jn, ∃ m : ℕ, (Polynomial.X ^ m : Polynomial ℚ) • x = 0) ∧
      (∀ x : Jn, ∃ y : Jn, (Polynomial.X : Polynomial ℚ) • y = x) := by
  let _ : Module (Polynomial ℚ) (circleComponentSubmodule n K) := circleComponentPolyModule n K
  obtain ⟨E, hEadd, hEmod, ι, hEnv⟩ :=
    TauCeti.exists_isInjectiveEnvelope (R := Polynomial ℚ) (M := circleComponentSubmodule n K)
  let _ : AddCommGroup E := hEadd
  let _ : Module (Polynomial ℚ) E := hEmod
  have _ : Module.Injective (Polynomial ℚ) E := hEnv.moduleInjective
  let Jn : Submodule (Polynomial ℚ) E :=
    { carrier := { e : E | ∃ m : ℕ, (Polynomial.X ^ m : Polynomial ℚ) • e = 0 }
      add_mem' := fun {a b} ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ⟨m₁ + m₂, by
        rw [smul_add, pow_add, mul_smul, smul_comm (Polynomial.X ^ m₁ : Polynomial ℚ),
          hm₁, smul_zero, zero_add, mul_smul, hm₂, smul_zero]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun r {e} ⟨m, hm⟩ ↦ ⟨m, by rw [smul_comm, hm, smul_zero]⟩ }
  have hι_mem : ∀ x : circleComponentSubmodule n K, ι x ∈ Jn := fun x ↦ by
    obtain ⟨s, hs, hsx⟩ := hK_tor x.1
    obtain ⟨k, hk⟩ := (circleEulerSubmonoid_monomial_and_finiteSupport hs).1 n
    refine ⟨k, ?_⟩
    rw [← map_smul]
    have h0 : (Polynomial.X ^ k : Polynomial ℚ) • x = 0 := Subtype.ext (by
      rw [circleComponentPolyModule_smul_val]
      have heq : (fun m : ℕ+ ↦ if m = n then (Polynomial.X ^ k : Polynomial ℚ) else 0 :
          CircleBorelProduct) = s * circleIdempotent n := by
        funext m; by_cases hm : m = n
        · subst hm; simp [circleIdempotent_self, hk]
        · simp [hm]
      rw [heq, mul_smul, (mem_circleComponentSubmodule_iff n).mp x.2, hsx]; simp)
    rw [h0, map_zero]
  let ιn : circleComponentSubmodule n K →ₗ[Polynomial ℚ] Jn := ι.codRestrict Jn hι_mem
  refine ⟨Jn, inferInstance, inferInstance, ιn, fun a b h ↦
    hEnv.injective (congrArg Subtype.val h), fun ⟨e, m, hm⟩ ↦ ⟨m, Subtype.ext hm⟩,
    fun ⟨e, m, hm⟩ ↦ ?_⟩
  let mulX : Polynomial ℚ →ₗ[Polynomial ℚ] Polynomial ℚ :=
    LinearMap.mulLeft (Polynomial ℚ) Polynomial.X
  have hmulX : Function.Injective mulX := fun a b h ↦ mul_left_cancel₀ Polynomial.X_ne_zero h
  obtain ⟨g, hg⟩ := Module.Injective.out mulX hmulX (LinearMap.toSpanSingleton (Polynomial ℚ) E e)
  have hXg : (Polynomial.X : Polynomial ℚ) • g 1 = e := by
    have h1 := hg 1; change g (Polynomial.X * 1) = (1 : Polynomial ℚ) • e at h1
    simpa [mul_one, ← smul_eq_mul, map_smul] using h1
  refine ⟨⟨g 1, m + 1, ?_⟩, Subtype.ext hXg⟩
  rw [pow_succ, mul_smul, hXg, hm]

private theorem circleTorsion_exists_divisible_embedding (K : Type) [AddCommGroup K]
    [Module CircleBorelProduct K]
    (hK_tor : ∀ x : K, ∃ s ∈ circleEulerSubmonoid, s • x = 0) :
    ∃ (J : Type) (_ : AddCommGroup J) (_ : Module CircleBorelProduct J)
      (_ : Module ℚ J) (_ : IsScalarTower ℚ CircleBorelProduct J)
      (ιK : K →ₗ[CircleBorelProduct] J)
      (hJ_tor : ∀ z : J, ∃ s ∈ circleEulerSubmonoid, s • z = 0),
      Function.Injective ιK ∧
      (∀ (n : ℕ+) (z : J), circleIdempotent n • z = z →
        ∃ w : J, circleIdempotent n • w = w ∧ circleRepEulerClass n • w = z) ∧
      Injective (eulerSplicedTorsion CircleBorelProduct circleEulerSubmonoid J hJ_tor) := by
  choose Jn hJnAdd hJnMod ιn hιn_inj hJn_tor hJn_div using circleComponent_poly_envelope K hK_tor
  let _ : ∀ n, AddCommGroup (Jn n) := hJnAdd
  let _ : ∀ n, Module (Polynomial ℚ) (Jn n) := hJnMod
  let J := ⨁ n : ℕ+, Jn n
  let _ : ∀ n : ℕ+, Module CircleBorelProduct (Jn n) := fun n ↦
    Module.compHom (Jn n) (Pi.evalRingHom (fun _ : ℕ+ ↦ Polynomial ℚ) n)
  let _ : ∀ n : ℕ+, Module ℚ (Jn n) := fun n ↦
    Module.compHom (Jn n) (algebraMap ℚ (Polynomial ℚ))
  have _ : ∀ n : ℕ+, IsScalarTower ℚ CircleBorelProduct (Jn n) := fun _ ↦
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let hJadd : AddCommGroup J := inferInstance
  let hJmod : Module CircleBorelProduct J := inferInstance
  let hJrat : Module ℚ J := inferInstance
  have hJtw : IsScalarTower ℚ CircleBorelProduct J :=
    IsScalarTower.of_algebraMap_smul fun q z ↦ by
      ext n
      change (algebraMap ℚ CircleBorelProduct q • z) n = (q • z) n
      rw [DirectSum.smul_apply, DirectSum.smul_apply]
      rfl
  have _ : IsScalarTower ℚ CircleBorelProduct J := hJtw
  have hJ_tor : ∀ z : J, ∃ s ∈ circleEulerSubmonoid, s • z = 0 := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => exact ⟨1, circleEulerSubmonoid.one_mem, smul_zero 1⟩
    | of n x =>
      obtain ⟨m, hm⟩ := hJn_tor n x
      refine ⟨circleRepEulerClass n ^ m,
        circleEulerSubmonoid.pow_mem (circleRepEulerClass_mem_circleEulerSubmonoid n) m, ?_⟩
      ext k; rw [DirectSum.smul_apply, DirectSum.zero_apply]
      by_cases hk : k = n
      · subst hk; change ((circleRepEulerClass k ^ m) k) • DirectSum.of Jn k x k = 0
        simp [circleRepEulerClass_apply, hm]
      · simp [DirectSum.of_eq_of_ne _ _ _ hk]
    | add _ _ h₁ h₂ =>
      obtain ⟨s₁, hs₁, hz₁⟩ := h₁; obtain ⟨s₂, hs₂, hz₂⟩ := h₂
      exact ⟨s₁ * s₂, circleEulerSubmonoid.mul_mem hs₁ hs₂, by
        rw [smul_add, mul_smul, smul_comm s₁ s₂, hz₁, smul_zero, zero_add, mul_smul, hz₂,
          smul_zero]⟩
  have hJ_div : ∀ (n : ℕ+) (z : J), circleIdempotent n • z = z →
      ∃ w : J, circleIdempotent n • w = w ∧ circleRepEulerClass n • w = z := fun n z hz ↦ by
    obtain ⟨y, hy⟩ := hJn_div n (z n)
    refine ⟨DirectSum.of Jn n y, ?_, ?_⟩
    · ext k; rw [DirectSum.smul_apply]
      by_cases hk : k = n
      · subst hk; simp only [DirectSum.of_eq_same]; change (circleIdempotent k k) • y = y
        rw [circleIdempotent_self, one_smul]
      · simp [DirectSum.of_eq_of_ne _ _ _ hk]
    · ext k; rw [DirectSum.smul_apply]
      by_cases hk : k = n
      · subst hk; change (circleRepEulerClass k k) • DirectSum.of Jn k y k = z k
        simp [circleRepEulerClass_apply, hy]
      · have hzk : z k = 0 := by
          have := congrArg (fun u : J ↦ u k) hz
          change circleIdempotent n k • z k = z k at this
          simpa [circleIdempotent_ne hk] using this.symm
        simp [DirectSum.of_eq_of_ne _ _ _ hk, hzk]
  have hJ_inj : Injective (eulerSplicedTorsion CircleBorelProduct circleEulerSubmonoid J hJ_tor) :=
    circleTorsion_injective_of_component_divisible J hJ_tor hJ_div
  let ιKComp : ∀ n : ℕ+, K →ₗ[CircleBorelProduct] J := fun n ↦
    { toFun := fun k ↦ DirectSum.of Jn n (ιn n ⟨circleIdempotent n • k,
        (mem_circleComponentSubmodule_iff _).mpr
          (by rw [← mul_smul, circleIdempotent_mul_self])⟩)
      map_add' := fun a b ↦ by
        have h1 : (⟨circleIdempotent n • (a + b),
            (mem_circleComponentSubmodule_iff _).mpr
              (by rw [← mul_smul, circleIdempotent_mul_self])⟩ :
              circleComponentSubmodule n K) =
            ⟨circleIdempotent n • a,
              (mem_circleComponentSubmodule_iff _).mpr
                (by rw [← mul_smul, circleIdempotent_mul_self])⟩ +
            ⟨circleIdempotent n • b,
              (mem_circleComponentSubmodule_iff _).mpr
                (by rw [← mul_smul, circleIdempotent_mul_self])⟩ := Subtype.ext (smul_add _ _ _)
        rw [h1, map_add, map_add]
      map_smul' := fun r k ↦ by
        ext m; rw [DirectSum.smul_apply]
        by_cases hm : m = n
        · subst hm
          let _ : Module (Polynomial ℚ) (circleComponentSubmodule m K) :=
            circleComponentPolyModule m K
          have h1 : (⟨circleIdempotent m • (r • k),
              (mem_circleComponentSubmodule_iff _).mpr
                (by rw [← mul_smul, circleIdempotent_mul_self])⟩ :
                circleComponentSubmodule m K) =
              (r m) • (⟨circleIdempotent m • k,
                (mem_circleComponentSubmodule_iff _).mpr
                  (by rw [← mul_smul, circleIdempotent_mul_self])⟩ :
                  circleComponentSubmodule m K) := by
            apply Subtype.ext
            rw [circleComponentPolyModule_smul_val]
            change circleIdempotent m • (r • k) =
              (fun j : ℕ+ ↦ if j = m then r m else 0) • (circleIdempotent m • k)
            rw [← mul_smul, ← mul_smul]
            congr 1; funext j; by_cases hj : j = m
            · subst hj; simp [circleIdempotent_self]
            · simp [hj]
          rw [h1, map_smul]
          change (DirectSum.of Jn m ((r m) • _)) m = (r m) • (DirectSum.of Jn m _) m; simp
        · simp [DirectSum.of_eq_of_ne _ _ _ hm] }
  have hιK_fin : ∀ k : K, { n : ℕ+ | ιKComp n k ≠ 0 }.Finite := fun k ↦ by
    obtain ⟨F, hF⟩ := circleTorsion_finite_idempotent_sum hK_tor k
    refine (Finset.finite_toSet F).subset fun n hn ↦ ?_
    by_contra hnot; apply hn
    have h0 : circleIdempotent n • k = 0 := by
      rw [hF, Finset.smul_sum]; exact Finset.sum_eq_zero fun m hm ↦ by
        have hnm : n ≠ m := fun heq ↦ hnot (heq ▸ hm)
        rw [← mul_smul, circleIdempotent_mul_of_ne hnm, zero_smul]
    change DirectSum.of Jn n (ιn n ⟨circleIdempotent n • k, _⟩) = 0
    have hsub : (⟨circleIdempotent n • k,
        (mem_circleComponentSubmodule_iff _).mpr
          (by rw [← mul_smul, circleIdempotent_mul_self])⟩ : circleComponentSubmodule n K) = 0 :=
      Subtype.ext h0
    rw [hsub, map_zero, map_zero]
  let ιKFun : K → J := fun k ↦ ∑ n ∈ (hιK_fin k).toFinset, ιKComp n k
  have hιK_eq : ∀ (k : K) (F : Finset ℕ+),
      (∀ n, ιKComp n k ≠ 0 → n ∈ F) → ιKFun k = ∑ n ∈ F, ιKComp n k := fun k F hF ↦
    Finset.sum_subset (fun n hn ↦ hF n ((hιK_fin k).mem_toFinset.mp hn)) fun n _ hnot ↦ by
      by_contra hne; exact hnot ((hιK_fin k).mem_toFinset.mpr hne)
  let ιK : K →ₗ[CircleBorelProduct] J :=
    { toFun := ιKFun
      map_add' := fun a b ↦ by
        let F := (hιK_fin a).toFinset ∪ (hιK_fin b).toFinset
        rw [hιK_eq (a + b) F (fun n hn ↦ by
            by_contra hnot; simp only [F, Finset.mem_union, not_or, Set.Finite.mem_toFinset,
              Set.mem_ofPred_eq, not_not] at hnot
            exact hn (by rw [map_add, hnot.1, hnot.2, add_zero])),
          hιK_eq a F (fun n hn ↦ Finset.mem_union_left _ ((hιK_fin a).mem_toFinset.mpr hn)),
          hιK_eq b F (fun n hn ↦ Finset.mem_union_right _ ((hιK_fin b).mem_toFinset.mpr hn)),
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ map_add (ιKComp n) a b
      map_smul' := fun r k ↦ by
        let F := (hιK_fin k).toFinset
        rw [hιK_eq (r • k) F (fun n hn ↦ by
            by_contra hnot; have h0 : ιKComp n k = 0 := by
              by_contra hne; exact hnot ((hιK_fin k).mem_toFinset.mpr hne)
            exact hn (by rw [map_smul, h0, smul_zero])), Finset.smul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ map_smul (ιKComp n) r k }
  have hιK_inj : Function.Injective ιK := fun a b hab ↦ by
    have h0 : ιK (a - b) = 0 := by rw [map_sub, hab, sub_self]
    obtain ⟨F, hF⟩ := circleTorsion_finite_idempotent_sum hK_tor (a - b)
    apply sub_eq_zero.mp; rw [hF]; refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hn0 : (ιK (a - b)) n = 0 := by rw [h0]; rfl
    have hsum_apply : ∀ (s : Finset ℕ+) (g : ℕ+ → J), (∑ m ∈ s, g m) n = ∑ m ∈ s, g m n := by
      intro s g; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
    have heval : (ιK (a - b)) n = ιn n ⟨circleIdempotent n • (a - b),
        (mem_circleComponentSubmodule_iff _).mpr
          (by rw [← mul_smul, circleIdempotent_mul_self])⟩ := by
      let G := (hιK_fin (a - b)).toFinset ∪ {n}
      rw [show ιK (a - b) = ∑ m ∈ G, ιKComp m (a - b) from hιK_eq (a - b) G (fun m hm ↦
          Finset.mem_union_left _ ((hιK_fin (a - b)).mem_toFinset.mpr hm)),
        hsum_apply, Finset.sum_eq_single n]
      · simp [ιKComp]
      · intro m _ hmn; simp [ιKComp, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn)]
      · intro h; exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self n)) h
    exact congrArg Subtype.val (hιn_inj n (heval.symm.trans (hn0.trans (map_zero (ιn n)).symm)))
  exact ⟨J, hJadd, hJmod, hJrat, hJtw, ιK, hJ_tor, hιK_inj, hJ_div, hJ_inj⟩

/-- Every object `X : CircleGreenleesModule` fits in a short exact sequence `0 → X → I₀ → I₁ → 0`
with both `I₀` and `I₁` injective. -/
theorem circleGreenlees_exists_shortExact_injective (X : CircleGreenleesModule) :
    ∃ (I0 I₁ : CircleGreenleesModule) (f : X ⟶ I0) (g : I0 ⟶ I₁) (hfg : f ≫ g = 0),
      Injective I0 ∧ Injective I₁ ∧ (ShortComplex.mk f g hfg).ShortExact := by
  let K := LinearMap.ker X.splicing
  have hK_tor : ∀ x : K, ∃ s ∈ circleEulerSubmonoid, s • x = 0 := fun ⟨x, hx⟩ ↦ by
    obtain ⟨s, hs, hsx⟩ := X.ker_torsion x hx; exact ⟨s, hs, Subtype.ext hsx⟩
  obtain ⟨J, hJadd, hJmod, hJrat, hJtw, ιK, hJ_tor, hιK_inj, hJ_div, hJ_inj⟩ :=
    circleTorsion_exists_divisible_embedding K hK_tor
  let _ := hJadd; let _ := hJmod; let _ := hJrat; have _ := hJtw
  let iK : eulerSplicedTorsion CircleBorelProduct circleEulerSubmonoid K hK_tor ⟶ X :=
    { borelHom := K.subtype, geomHom := 0, comm := fun k ↦ by
        change X.splicing k.1 = _; rw [k.2]; simp }
  have _ : Mono iK := eulerSpliced_mono_of_injective iK Subtype.val_injective
    (fun a b _ ↦ Subsingleton.elim (α := PUnit) a b)
  let fK : eulerSplicedTorsion CircleBorelProduct circleEulerSubmonoid K hK_tor ⟶
      eulerSplicedTorsion CircleBorelProduct circleEulerSubmonoid J hJ_tor :=
    { borelHom := ιK, geomHom := 0, comm := fun _ ↦ rfl }
  obtain ⟨φ, hφ⟩ := hJ_inj.factors fK iK
  let φb : X.borelMod →ₗ[CircleBorelProduct] J := φ.borelHom
  let I0_mod := (CircleTateRing ⊗[ℚ] X.geomFixed) × J
  let I0 : CircleGreenleesModule :=
    { borelMod := I0_mod, geomFixed := X.geomFixed
      splicing := LinearMap.fst CircleBorelProduct (CircleTateRing ⊗[ℚ] X.geomFixed) J
      ker_torsion := fun ⟨a, j⟩ h ↦ by
        have ha : a = 0 := h; obtain ⟨s, hs, hsj⟩ := hJ_tor j
        exact ⟨s, hs, Prod.ext (by change s • a = 0; rw [ha, smul_zero]) hsj⟩
      coker_torsion := fun y ↦ ⟨1, circleEulerSubmonoid.one_mem, (y, 0),
        by change y = (1 : CircleBorelProduct) • y; simp⟩ }
  have hI0_inj : Injective I0 := {
    factors := fun {A B} g j _ ↦ by
      have hFree :=
        eulerSplicedFreeInj_injective CircleBorelProduct circleEulerSubmonoid X.geomFixed
      let g₁ : A ⟶ eulerSplicedFreeInj CircleBorelProduct circleEulerSubmonoid X.geomFixed :=
        { borelHom := (LinearMap.fst _ _ _).comp g.borelHom, geomHom := g.geomHom
          comm := fun a ↦ g.comm a }
      let g₂ : A ⟶ eulerSplicedTorsion CircleBorelProduct circleEulerSubmonoid J hJ_tor :=
        { borelHom := (LinearMap.snd _ _ _).comp g.borelHom, geomHom := 0
          comm := fun a ↦ by
            change (0 : CircleTateRing ⊗[ℚ] PUnit) =
              LinearMap.lTensor CircleTateRing (0 : A.geomFixed →ₗ[ℚ] PUnit) (A.splicing a)
            induction A.splicing a using TensorProduct.inductionOn with
            | tmul _ _ => simp
            | add _ _ _ _ => simp }
      obtain ⟨h₁, hh₁⟩ := hFree.factors g₁ j; obtain ⟨h₂, hh₂⟩ := hJ_inj.factors g₂ j
      refine ⟨{ borelHom := h₁.borelHom.prod h₂.borelHom, geomHom := h₁.geomHom
                comm := fun b ↦ h₁.comm b }, ?_⟩
      refine eulerSplicedHom_ext (LinearMap.ext fun a ↦ Prod.ext ?_ ?_) ?_
      · exact LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hh₁) a
      · exact LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hh₂) a
      · exact LinearMap.ext fun a ↦ LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom hh₁) a }
  let emb : X.borelMod →ₗ[CircleBorelProduct] I0_mod := X.splicing.prod φb
  have hemb_inj : Function.Injective emb := fun x₁ x₂ h ↦ by
    have h1 : X.splicing (x₁ - x₂) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Prod.fst h
    have h2 : φb (x₁ - x₂) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Prod.snd h
    have h3 : ιK ⟨x₁ - x₂, h1⟩ = 0 :=
      (LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hφ) ⟨x₁ - x₂, h1⟩).symm.trans h2
    exact sub_eq_zero.mp (congrArg Subtype.val (hιK_inj (h3.trans (map_zero ιK).symm)))
  let Q := I0_mod ⧸ LinearMap.range emb
  have hQ_tor : ∀ q : Q, ∃ s ∈ circleEulerSubmonoid, s • q = 0 := fun q ↦ by
    obtain ⟨⟨a, j⟩, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range emb) q
    obtain ⟨s₁, hs₁, x, hx⟩ := X.coker_torsion a
    obtain ⟨s₂, hs₂, hs₂j⟩ := hJ_tor (s₁ • j - φb x)
    refine ⟨s₂ * s₁, circleEulerSubmonoid.mul_mem hs₂ hs₁, ?_⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨s₂ • x, Prod.ext ?_ ?_⟩
    · change X.splicing (s₂ • x) = (s₂ * s₁) • a; rw [map_smul, hx, mul_smul]
    · change φb (s₂ • x) = (s₂ * s₁) • j; rw [map_smul, mul_smul]
      exact (sub_eq_zero.mp (by simpa [smul_sub] using hs₂j)).symm
  have hQ_div : ∀ (n : ℕ+) (q : Q), circleIdempotent n • q = q →
      ∃ q' : Q, circleIdempotent n • q' = q' ∧ circleRepEulerClass n • q' = q := fun n q hq ↦ by
    obtain ⟨⟨a, j⟩, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range emb) q
    let a' := circleIdempotent n • a; let j' := circleIdempotent n • j
    have ha'_div : ∃ b : CircleTateRing ⊗[ℚ] X.geomFixed,
        circleIdempotent n • b = b ∧ circleRepEulerClass n • b = a' := by
      have hu_unit := IsLocalization.map_units (M := circleEulerSubmonoid) CircleTateRing
        ⟨circleRepEulerClass n, circleRepEulerClass_mem_circleEulerSubmonoid n⟩
      let u := hu_unit.unit
      have hu_val : (u : CircleTateRing) =
          algebraMap CircleBorelProduct CircleTateRing (circleRepEulerClass n) := hu_unit.unit_spec
      refine ⟨u.inv • a', ?_, ?_⟩
      · rw [← algebraMap_smul CircleTateRing (circleIdempotent n), smul_smul,
          mul_comm _ u.inv, ← smul_smul, algebraMap_smul, ← mul_smul, circleIdempotent_mul_self]
      · rw [← algebraMap_smul CircleTateRing (circleRepEulerClass n), smul_smul, ← hu_val,
          u.val_inv, one_smul]
    obtain ⟨b, hb_idem, hb_eq⟩ := ha'_div
    obtain ⟨w, hw_idem, hw_eq⟩ := hJ_div n j' (by
      change circleIdempotent n • (circleIdempotent n • j) = circleIdempotent n • j
      rw [← mul_smul, circleIdempotent_mul_self])
    refine ⟨Submodule.mkQ (LinearMap.range emb) (b, w), ?_, ?_⟩
    · rw [← map_smul]; congr 1; exact Prod.ext hb_idem hw_idem
    · rw [← map_smul, ← hq, ← map_smul]; congr 1; exact Prod.ext hb_eq hw_eq
  let I₁ := eulerSplicedTorsion CircleBorelProduct circleEulerSubmonoid Q hQ_tor
  have hI₁_inj : Injective I₁ := circleTorsion_injective_of_component_divisible Q hQ_tor hQ_div
  let f : X ⟶ I0 :=
    { borelHom := emb, geomHom := LinearMap.id, comm := fun x ↦ by
        change X.splicing x = LinearMap.lTensor CircleTateRing LinearMap.id (X.splicing x); simp }
  let g : I0 ⟶ I₁ :=
    { borelHom := Submodule.mkQ (LinearMap.range emb), geomHom := 0, comm := fun z ↦ by
        change (0 : CircleTateRing ⊗[ℚ] PUnit) =
          LinearMap.lTensor CircleTateRing (0 : X.geomFixed →ₗ[ℚ] PUnit) (I0.splicing z)
        induction I0.splicing z using TensorProduct.inductionOn with
        | tmul _ _ => simp
        | add _ _ _ _ => simp }
  have hfg : f ≫ g = 0 := eulerSplicedHom_ext
    (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)
    (LinearMap.ext fun _ ↦ rfl)
  exact ⟨I0, I₁, f, g, hfg, hI0_inj, hI₁_inj,
    eulerSpliced_shortExact (ShortComplex.mk f g hfg) hemb_inj Function.injective_id
      (Submodule.mkQ_surjective _) (fun _ ↦ ⟨0, Subsingleton.elim (α := PUnit) _ _⟩)
      (fun y hy ↦ (Submodule.Quotient.mk_eq_zero _).mp hy) (fun v _ ↦ ⟨v, rfl⟩)⟩

end

end PaperLib.AlgebraicTopology.GreenleesRationalTorus
