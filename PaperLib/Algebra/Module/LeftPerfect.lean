module

public import PaperLib.RingTheory.FinitisticDimension.Perfect
public import PaperLib.RingTheory.Flat.PureInjective

import TauCeti.Algebra.Category.ModuleCat.Projective.SequentialColimit
import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.RingTheory.Idempotents.Semiperfect
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Left T-Nilpotent Ideals and Noncommutative Bass's Theorem P

This module develops left T-nilpotent ideals over general (not necessarily commutative) associative
unital rings `R`, establishes Nakayama's lemma and superfluity for arbitrary modules, and proves
the noncommutative Bass Theorem P characterizing left perfect rings:

1. **Left T-nilpotent ideals (`Ideal.IsLeftTNilpotent`)**: using the ordered finite prefix product
   `Ideal.leftSeqProd a n = a 0 * a 1 * ... * a (n - 1)`, a left ideal `I` of `R` is left
   T-nilpotent if every sequence `a : ℕ → R` in `I` satisfies `Ideal.leftSeqProd a N = 0` for
   some `N`. We establish closure under nilpotent ideals, nilness, containment in `Ring.jacobson R`,
   downward closure, preservation along surjective ring homomorphisms, equivalence with
   `Ideal.IsTNilpotent` over commutative rings, Nakayama's lemma (`Subsingleton M` when
   `I • ⊤ = ⊤`) for arbitrary left `R`-modules, and superfluity of `I • ⊤`.
2. **Noncommutative Bass's Theorem P (`Ring.isLeftPerfect_ring_tfae`)**: for any ring `R : Type u`,
   the following four conditions are equivalent:
   1. `R` is left perfect (`Ring.IsLeftPerfect R`);
   2. `R` satisfies DCC on principal right ideals (`Ring.HasDCCPrincipalRightIdeals R`);
   3. every left `R`-module in `Type u` satisfying `Module.IsFlat R M` is projective;
   4. `R ⧸ Ring.jacobson R` is a semisimple ring and `Ring.jacobson R` is left T-nilpotent.
3. **Structural corollaries and non-vacuity witnesses**: consequences of `Ring.IsLeftPerfect R`,
   universe-polymorphic projective covers (`Ring.IsLeftPerfect.exists_isProjectiveCover_univ`),
   existence of maximal submodules for nontrivial projective modules, and concrete witnesses that
   `Matrix (Fin 2) (Fin 2) ℚ` is left perfect (and noncommutative) whereas `ℤ` fails DCC on
   principal right ideals.

## Main declarations

- `Ideal.leftSeqProd`, `Ideal.leftSeqProd_zero`, `Ideal.leftSeqProd_succ`, `Ideal.IsLeftTNilpotent`,
  `Ideal.isLeftTNilpotent_def`, `Ideal.isLeftTNilpotent_iff`,
  `Ideal.IsLeftTNilpotent.of_isNilpotent`, `Ideal.IsLeftTNilpotent.isNil`,
  `Ideal.IsLeftTNilpotent.le_jacobson`, `Ideal.IsLeftTNilpotent.of_le`,
  `Ideal.isLeftTNilpotent_bot`, `Ideal.IsLeftTNilpotent.map`,
  `Ideal.isLeftTNilpotent_iff_isTNilpotent`, `Ideal.IsLeftTNilpotent.nakayama`,
  `Ideal.IsLeftTNilpotent.isSuperfluous`
- `Ring.HasDCCPrincipalRightIdeals`, `Ring.hasDCCPrincipalRightIdeals_def`,
  `Ring.hasDCCPrincipalRightIdeals_iff`, `Ring.isLeftPerfect_ring_tfae`
- `Ring.IsLeftPerfect.isSemisimpleRing_quotient_jacobson`,
  `Ring.IsLeftPerfect.isLeftTNilpotent_jacobson`, `Ring.IsLeftPerfect.hasDCCPrincipalRightIdeals`,
  `Ring.IsLeftPerfect.projective_of_isFlat`, `Ring.IsLeftPerfect.exists_isProjectiveCover_univ`,
  `Ring.IsLeftPerfect.exists_coatom_of_projective`
- `Ring.isLeftPerfect_matrix_two_rat`, `Ring.not_hasDCCPrincipalRightIdeals_int`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DirectSum

/-! ### 1. Left T-nilpotent ideals -/

namespace Ideal

section LeftTNilpotent

variable {R : Type*} [Ring R]

/-- The ordered left-to-right prefix product `a 0 * a 1 * ... * a (n - 1)` of a sequence
`a : ℕ → R` in a (possibly noncommutative) ring `R`. -/
def leftSeqProd (a : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => leftSeqProd a n * a n

@[simp]
theorem leftSeqProd_zero (a : ℕ → R) : leftSeqProd a 0 = 1 := rfl

@[simp]
theorem leftSeqProd_succ (a : ℕ → R) (n : ℕ) :
    leftSeqProd a (n + 1) = leftSeqProd a n * a n := rfl

/-- A left ideal `I` of a ring `R` is **left T-nilpotent** if every sequence `a : ℕ → R` of
elements of `I` has a vanishing finite left-to-right product `Ideal.leftSeqProd a N = 0`. -/
def IsLeftTNilpotent (I : Ideal R) : Prop :=
  ∀ a : ℕ → R, (∀ n, a n ∈ I) → ∃ N : ℕ, leftSeqProd a N = 0

/-- Definitional expansion of `Ideal.IsLeftTNilpotent`. -/
theorem isLeftTNilpotent_def (I : Ideal R) :
    I.IsLeftTNilpotent = (∀ a : ℕ → R, (∀ n, a n ∈ I) → ∃ N : ℕ, leftSeqProd a N = 0) := rfl

/-- Logical equivalence characterization of `Ideal.IsLeftTNilpotent`. -/
@[grind =]
theorem isLeftTNilpotent_iff {I : Ideal R} :
    I.IsLeftTNilpotent ↔ ∀ a : ℕ → R, (∀ n, a n ∈ I) → ∃ N : ℕ, leftSeqProd a N = 0 := Iff.rfl

/-- Every nilpotent ideal is left T-nilpotent. -/
theorem IsLeftTNilpotent.of_isNilpotent {I : Ideal R} (hI : IsNilpotent I) :
    I.IsLeftTNilpotent := by
  obtain ⟨N, hN⟩ := hI; refine fun a ha ↦ ⟨N, Ideal.mem_bot.mp ?_⟩
  rw [← Ideal.zero_eq_bot, ← hN]; clear hN
  induction N with
  | zero => rw [leftSeqProd_zero, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih => rw [leftSeqProd_succ, Submodule.pow_succ]; exact Ideal.mul_mem_mul ih (ha n)

/-- Every element of a left T-nilpotent ideal is nilpotent. -/
theorem IsLeftTNilpotent.isNil {I : Ideal R} (hI : I.IsLeftTNilpotent) :
    ∀ x ∈ I, IsNilpotent x := fun x hx ↦ by
  obtain ⟨N, hN⟩ := hI (fun _ ↦ x) (fun _ ↦ hx); refine ⟨N, ?_⟩
  have hpow (n : ℕ) : x ^ n = leftSeqProd (fun _ ↦ x) n := by
    induction n with | zero => simp | succ n ih => rw [pow_succ, leftSeqProd_succ, ih]
  rw [hpow N, hN]

/-- Every left T-nilpotent ideal is contained in the Jacobson radical `Ring.jacobson R`. -/
theorem IsLeftTNilpotent.le_jacobson {I : Ideal R} (hI : I.IsLeftTNilpotent) :
    I ≤ Ring.jacobson R := fun _ hx ↦
  TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ hI.isNil _ (I.mul_mem_left y hx)

/-- Any ideal contained in a left T-nilpotent ideal is left T-nilpotent. -/
theorem IsLeftTNilpotent.of_le {I J : Ideal R} (hJ : J.IsLeftTNilpotent) (hIJ : I ≤ J) :
    I.IsLeftTNilpotent := fun a ha ↦ hJ a fun n ↦ hIJ (ha n)

/-- The zero ideal is left T-nilpotent. -/
@[simp]
theorem isLeftTNilpotent_bot : (⊥ : Ideal R).IsLeftTNilpotent :=
  IsLeftTNilpotent.of_isNilpotent ⟨1, by simp⟩

/-- Left T-nilpotence is preserved under surjective ring homomorphisms. -/
theorem IsLeftTNilpotent.map {S : Type*} [Ring S] {f : R →+* S} (hf : Function.Surjective f)
    {I : Ideal R} (hI : I.IsLeftTNilpotent) : (I.map f).IsLeftTNilpotent := fun b hb ↦ by
  choose a ha hfa using fun n ↦ (Ideal.mem_map_iff_of_surjective f hf).mp (hb n)
  obtain ⟨N, hN⟩ := hI a ha; refine ⟨N, ?_⟩
  have hprod (k : ℕ) : leftSeqProd b k = f (leftSeqProd a k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [leftSeqProd_succ, leftSeqProd_succ, map_mul, ih, hfa k]
  rw [hprod N, hN, map_zero]

/-- **Left T-nilpotent Nakayama lemma for arbitrary modules**: if `I` is left T-nilpotent and
`I • ⊤ = ⊤` for any left `R`-module `M` (not assumed finitely generated), then `M` is
subsingleton. -/
theorem IsLeftTNilpotent.nakayama {I : Ideal R} (hI : I.IsLeftTNilpotent)
    {M : Type*} [AddCommGroup M] [Module R M]
    (hM : I • (⊤ : Submodule R M) = ⊤) : Subsingleton M := by
  by_contra hnt; rw [not_subsingleton_iff_nontrivial] at hnt
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have hstep : ∀ (r : R) (x : M), r • x ≠ 0 → ∃ a ∈ I, ∃ y : M, (r * a) • y ≠ 0 := by
    intro r x hrx; by_contra hall; push Not at hall
    have hx : x ∈ I • (⊤ : Submodule R M) := by rw [hM]; exact Submodule.mem_top
    exact hrx <| Submodule.smul_induction_on hx
      (fun a ha y _ ↦ by rw [← mul_smul]; exact hall a ha y)
      (fun x₁ x₂ h₁ h₂ ↦ by rw [smul_add, h₁, h₂, add_zero])
  let step : ∀ (_ : ℕ) (p : {p : R × M // p.1 • p.2 ≠ 0}),
      Σ' (a : R) (_ : a ∈ I) (y : M), (p.1.1 * a) • y ≠ 0 := fun _ p ↦
    let h := hstep p.1.1 p.1.2 p.2
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.choose, h.choose_spec.2.choose_spec⟩
  let recSeq : ℕ → {p : R × M // p.1 • p.2 ≠ 0} :=
    Nat.rec ⟨(1, m₀), by simpa using hm₀⟩ fun n prev ↦
      let s := step n prev; ⟨(prev.1.1 * s.1, s.2.2.1), s.2.2.2⟩
  let a : ℕ → R := fun n ↦ (step n (recSeq n)).1
  have hprod (n : ℕ) : (recSeq n).1.1 = leftSeqProd a n := by
    induction n with | zero => rfl | succ n ih => rw [leftSeqProd_succ]; exact congrArg (· * a n) ih
  obtain ⟨N, hN⟩ := hI a fun n ↦ (step n (recSeq n)).2.1
  have hne := (recSeq N).2; rw [hprod N, hN, zero_smul] at hne; exact hne rfl

/-- If `I` is left T-nilpotent, then `I • ⊤` is superfluous in every left `R`-module `M`. -/
theorem IsLeftTNilpotent.isSuperfluous {I : Ideal R} (hI : I.IsLeftTNilpotent)
    (M : Type*) [AddCommGroup M] [Module R M] :
    TauCeti.IsSuperfluous (I • (⊤ : Submodule R M)) :=
  TauCeti.isSuperfluous_iff.mpr fun K hK ↦ by
    have hq : I • (⊤ : Submodule R (M ⧸ K)) = ⊤ := eq_top_iff.mpr fun z _ ↦ by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective K z
      obtain ⟨x, hx, k, hk, rfl⟩ := Submodule.mem_sup.mp (hK ▸ Submodule.mem_top (x := m))
      rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero K).mpr hk, add_zero]
      have hmap : Submodule.map K.mkQ (I • (⊤ : Submodule R M)) ≤
          I • (⊤ : Submodule R (M ⧸ K)) := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
      exact hmap ⟨x, hx, rfl⟩
    have hsub : Subsingleton (M ⧸ K) := hI.nakayama hq
    exact eq_top_iff.mpr fun m _ ↦ (Submodule.Quotient.mk_eq_zero K).mp (Subsingleton.elim _ 0)

end LeftTNilpotent

/-- Over a commutative ring, left T-nilpotence coincides with `Ideal.IsTNilpotent`. -/
theorem isLeftTNilpotent_iff_isTNilpotent {R : Type*} [CommRing R] (I : Ideal R) :
    I.IsLeftTNilpotent ↔ I.IsTNilpotent := by
  have hprod (a : ℕ → R) (n : ℕ) : leftSeqProd a n = (Finset.range n).prod a := by
    induction n with | zero => simp | succ n ih => rw [leftSeqProd_succ, Finset.prod_range_succ, ih]
  simp only [isLeftTNilpotent_iff, Ideal.isTNilpotent_iff, hprod]

end Ideal

/-! ### 2. Noncommutative Bass's Theorem P -/

namespace Ring

section BassTheoremP

universe u v

/-- A ring `R` has **DCC on principal right ideals** if every descending chain
`a 0 * R ⊇ a 1 * R ⊇ ...` of principal right ideals (`a (n + 1) = a n * c n`) stabilizes at
some index `N` (`a N = a (N + 1) * d`). -/
def HasDCCPrincipalRightIdeals (R : Type u) [Ring R] : Prop :=
  ∀ a : ℕ → R, (∀ n, ∃ c : R, a (n + 1) = a n * c) → ∃ N : ℕ, ∃ d : R, a N = a (N + 1) * d

/-- Definitional expansion of `Ring.HasDCCPrincipalRightIdeals`. -/
theorem hasDCCPrincipalRightIdeals_def (R : Type u) [Ring R] :
    HasDCCPrincipalRightIdeals R = (∀ a : ℕ → R, (∀ n, ∃ c : R, a (n + 1) = a n * c) →
      ∃ N : ℕ, ∃ d : R, a N = a (N + 1) * d) := rfl

/-- Logical equivalence characterization of `Ring.HasDCCPrincipalRightIdeals`. -/
@[grind =]
theorem hasDCCPrincipalRightIdeals_iff (R : Type u) [Ring R] :
    HasDCCPrincipalRightIdeals R ↔ ∀ a : ℕ → R, (∀ n, ∃ c : R, a (n + 1) = a n * c) →
      ∃ N : ℕ, ∃ d : R, a N = a (N + 1) * d := Iff.rfl

private lemma projective_of_isFlat_of_isProjectiveCover {R : Type u} [Ring R]
    {P M : Type u} [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    (hM : Module.IsFlat R M) {f : P →ₗ[R] M} (hf : TauCeti.IsProjectiveCover f) :
    Module.Projective R M := by
  have hprojP : Module.Projective R P := hf.projective
  have hker_bot : LinearMap.ker f = ⊥ := eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot _).mpr <| by
    by_contra hx0
    obtain ⟨s, hs⟩ := Module.projective_def.mp hf.projective
    classical
    let S : Finset P := (s x).support
    let incl : (S →₀ R) →ₗ[R] P := Finsupp.linearCombination R fun q : S ↦ q.1
    let sx_S : S →₀ R := ∑ q ∈ S.attach, Finsupp.single q (s x q.1)
    have hincl_sx : incl sx_S = x := by
      simp only [incl, sx_S, map_sum, Finsupp.linearCombination_single]
      rw [Finset.sum_attach S (fun p ↦ s x p • p)]
      simpa [S, Finsupp.linearCombination_apply, Finsupp.sum] using hs x
    let K : Submodule R (S →₀ R) := Submodule.span R {sx_S}
    have hKle : K ≤ LinearMap.ker (f ∘ₗ incl) := (Submodule.span_singleton_le_iff_mem sx_S _).mpr
      (by rw [LinearMap.mem_ker, LinearMap.comp_apply, hincl_sx, hx])
    have : Module.FinitePresentation R ((S →₀ R) ⧸ K) := Module.finitePresentation_of_surjective
      K.mkQ K.mkQ_surjective (by simpa [K.ker_mkQ] using Submodule.fg_span_singleton sx_S)
    obtain ⟨k, g, y, hy⟩ := (Module.isFlat_iff R M).mp hM (K.liftQ (f ∘ₗ incl) hKle)
    let a : (S →₀ R) →ₗ[R] (Fin k →₀ R) := g.comp K.mkQ
    have hya : f ∘ₗ incl = y ∘ₗ a := by rw [← K.liftQ_mkQ (f ∘ₗ incl) hKle, hy]; rfl
    have has : a sx_S = 0 := by
      dsimp only [a, LinearMap.comp_apply]
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr
        (Submodule.mem_span_singleton_self sx_S), map_zero]
    obtain ⟨u, hfu⟩ := Module.projective_lifting_property f y hf.surjective
    let ψ : (P →₀ R) →ₗ[R] P := Finsupp.linearCombination R fun q : P ↦
      if hq : q ∈ S then u (a (Finsupp.single ⟨q, hq⟩ 1)) else q
    have hfψ : f ∘ₗ ψ = f ∘ₗ Finsupp.linearCombination R id := by
      ext q; simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ψ,
        Finsupp.linearCombination_single, one_smul, id_eq]
      split_ifs with hq
      · calc f (u (a (Finsupp.single ⟨q, hq⟩ 1))) = y (a (Finsupp.single ⟨q, hq⟩ 1)) :=
            LinearMap.congr_fun hfu _
          _ = (f ∘ₗ incl) (Finsupp.single ⟨q, hq⟩ 1) := LinearMap.congr_fun hya.symm _
          _ = f q := by rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul]
      · rfl
    have hfφ : f ∘ₗ (ψ ∘ₗ s) = f := LinearMap.ext fun p ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        show f (ψ (s p)) = f (Finsupp.linearCombination R id (s p)) from
          LinearMap.congr_fun hfψ (s p), hs p]
    have hφx : (ψ ∘ₗ s) x = 0 := by
      change ψ (s x) = 0; rw [← (s x).sum_single, Finsupp.sum, map_sum]
      calc ∑ q ∈ S, ψ (Finsupp.single q (s x q))
          = ∑ q ∈ S.attach, s x q.1 • u (a (Finsupp.single q 1)) := by
            rw [← Finset.sum_attach S]; exact Finset.sum_congr rfl fun q _ ↦ by simp [ψ, q.2]
        _ = u (a sx_S) := by
            simp only [sx_S, map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
        _ = 0 := by rw [has, map_zero]
    exact hx0 ((hf.bijective_of_comp_eq hf hfφ).1 (hφx.trans (map_zero _).symm))
  exact Module.Projective.of_equiv'
    (LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hker_bot, hf.surjective⟩)

private lemma exists_stage_of_colimit {R : Type u} [Ring R] (F : ℕ ⥤ ModuleCat.{u} R)
    (m : (Limits.colimit F : ModuleCat.{u} R)) :
    ∃ (k : ℕ) (x : F.obj k), (Limits.colimit.ι F k).hom x = m := by
  have hmono : Monotone fun k : ℕ ↦ LinearMap.range (Limits.colimit.ι F k).hom := by
    intro i j hij _ ⟨x, hx⟩
    exact ⟨(F.map (homOfLE hij)).hom x, by
      rw [← hx]; exact LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (Limits.colimit.w F (homOfLE hij))) x⟩
  have htop := TauCeti.ModuleCat.iSup_range_eq_top_of_isColimit (Limits.colimit.isColimit F)
  obtain ⟨k, x, hx⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp
    (htop ▸ Submodule.mem_top (x := m))
  exact ⟨k, x, hx⟩

private lemma exists_map_eq_zero_of_colimit_eq_zero {R : Type u} [Ring R]
    (F : ℕ ⥤ ModuleCat.{u} R) {k : ℕ} {x : F.obj k}
    (hx : (Limits.colimit.ι F k).hom x = 0) :
    ∃ m : ℕ, ∃ hkm : k ≤ m, (F.map (homOfLE hkm)).hom x = 0 := by
  let S := ModuleCat.telescopeShortComplex F (Limits.colimit.cocone F)
  have hS : S.ShortExact :=
    ModuleCat.shortExact_telescopeShortComplex F (Limits.colimit.isColimit F)
  let e₁ := eqToIso (ModuleCat.telescopeShortComplex_X₁ F (Limits.colimit.cocone F))
  let e₂ := eqToIso (ModuleCat.telescopeShortComplex_X₂ F (Limits.colimit.cocone F))
  let e₃ := eqToIso (ModuleCat.telescopeShortComplex_X₃ F (Limits.colimit.cocone F))
  have hSf_eq : S.f = e₁.hom ≫ ModuleCat.ofHom (ModuleCat.telescopeDiff F) ≫ e₂.inv :=
    ModuleCat.telescopeShortComplex_f F (Limits.colimit.cocone F)
  have hSg_eq : S.g = e₂.hom ≫ ConcreteCategory.ofHom (C := ModuleCat R)
      (X := ModuleCat.of R (⨁ n, F.obj n)) (Y := (Limits.colimit.cocone F).pt)
      (DirectSum.toModule R ℕ (Limits.colimit.cocone F).pt
        fun n ↦ ((Limits.colimit.cocone F).ι.app n).hom) ≫ e₃.inv :=
    ModuleCat.telescopeShortComplex_g F (Limits.colimit.cocone F)
  have hzero : S.g.hom (e₂.inv.hom (DirectSum.lof R ℕ (fun n ↦ F.obj n) k x)) = 0 := by
    have hcomp : e₂.inv ≫ S.g = ConcreteCategory.ofHom (C := ModuleCat R)
        (X := ModuleCat.of R (⨁ n, F.obj n)) (Y := (Limits.colimit.cocone F).pt)
        (DirectSum.toModule R ℕ (Limits.colimit.cocone F).pt
          fun n ↦ ((Limits.colimit.cocone F).ι.app n).hom) ≫ e₃.inv := by
      rw [hSg_eq, Iso.inv_hom_id_assoc]
    have hap := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp)
      (DirectSum.lof R ℕ (fun n ↦ F.obj n) k x)
    change S.g.hom (e₂.inv.hom _) = e₃.inv.hom (DirectSum.toModule R ℕ _ _ _) at hap
    rw [hap, DirectSum.toModule_lof]; exact (congrArg e₃.inv.hom hx).trans (map_zero _)
  obtain ⟨y, hy⟩ :=
    (((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact) _).mp hzero
  have hf : e₁.hom ≫ ModuleCat.ofHom (ModuleCat.telescopeDiff F) = S.f ≫ e₂.hom := by
    rw [hSf_eq, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let a : ⨁ n, F.obj n := e₁.hom.hom y
  have ha : ModuleCat.telescopeDiff F a = DirectSum.lof R ℕ (fun n ↦ F.obj n) k x := by
    simpa [a] using (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hf) y).trans
      (congrArg e₂.hom.hom hy)
  have hlt (m : ℕ) (hm : m < k) : a m = 0 := by
    induction m with
    | zero => simpa [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hm.ne] using congr($ha 0)
    | succ m ih =>
      simpa [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hm.ne, ih (by omega)] using
        congr($ha (m + 1))
  have hk : a k = x := by
    rcases k with _ | k
    · simpa [DirectSum.lof_eq_of] using congr($ha 0)
    · simpa [DirectSum.lof_eq_of, hlt k (by omega)] using congr($ha (k + 1))
  have hsucc (m : ℕ) (hm : k ≤ m) :
      a (m + 1) = (F.map (homOfLE (m.le_add_right 1))).hom (a m) := by
    have h := congr($ha (m + 1))
    simp only [ModuleCat.telescopeDiff_apply_succ, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne _ _ _ (by omega : m + 1 ≠ k)] at h
    exact sub_eq_zero.1 h
  have hiter (d : ℕ) : a (k + d) = (F.map (homOfLE (Nat.le_add_right k d))).hom x := by
    induction d with
    | zero =>
      calc a (k + 0) = x := hk
        _ = (F.map (𝟙 k)).hom x := by simp
        _ = (F.map (homOfLE (Nat.le_add_right k 0))).hom x := by rw [Subsingleton.elim (𝟙 k)]
    | succ d ih =>
      have hcomp : homOfLE (Nat.le_add_right k d) ≫ homOfLE ((k + d).le_add_right 1) =
          homOfLE (Nat.le_add_right k (d + 1)) := Subsingleton.elim _ _
      calc a (k + (d + 1)) = (F.map (homOfLE ((k + d).le_add_right 1))).hom (a (k + d)) :=
            hsucc (k + d) (Nat.le_add_right k d)
        _ = (F.map (homOfLE (Nat.le_add_right k d) ≫
              homOfLE ((k + d).le_add_right 1))).hom x := by
            rw [ih, F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
        _ = (F.map (homOfLE (Nat.le_add_right k (d + 1)))).hom x := by rw [hcomp]
  classical
  let d : ℕ := a.support.sup id + 1
  refine ⟨k + d, Nat.le_add_right k d, ?_⟩
  rw [← hiter d]
  exact DFinsupp.notMem_support_iff.mp fun hmem ↦
    by have hle : k + d ≤ a.support.sup id := Finset.le_sup (f := id) hmem; omega

private lemma isFlat_colimit_of_sequence {R : Type u} [Ring R] (c : ℕ → R) :
    let F : ℕ ⥤ ModuleCat.{u} R :=
      CategoryTheory.Functor.ofSequence (fun n ↦ ModuleCat.ofHom (LinearMap.mulRight R (c n)))
    Module.IsFlat R (Limits.colimit F : ModuleCat.{u} R) := by
  intro F P _ _ _ φ
  obtain ⟨n, m, p, q, hp, hpq⟩ := Module.FinitePresentation.exists_fin' R P
  have hker_eq : LinearMap.range q = LinearMap.ker p := (LinearMap.exact_iff.mp hpq).symm
  choose k x hx using fun i : Fin n ↦ exists_stage_of_colimit F (φ (p (Pi.single i 1)))
  let N₁ : ℕ := Finset.univ.sup k
  let y (i : Fin n) : F.obj N₁ :=
    (F.map (homOfLE (Finset.le_sup (Finset.mem_univ i)))).hom (x i)
  let g₁ : (Fin n → R) →ₗ[R] F.obj N₁ :=
    { toFun := fun v ↦ ∑ i : Fin n, v i • y i
      map_add' := fun v w ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by simp [Finset.smul_sum, smul_smul] }
  have hdecomp {l : ℕ} (v : Fin l → R) : v = ∑ i : Fin l, v i • Pi.single i (1 : R) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hg₁ : (Limits.colimit.ι F N₁).hom ∘ₗ g₁ = φ ∘ₗ p := LinearMap.ext fun v ↦ by
    conv_rhs => rw [hdecomp v]
    simp only [LinearMap.comp_apply, map_sum, map_smul, g₁, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (v i • ·) <|
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Limits.colimit.w F
        (homOfLE (Finset.le_sup (f := k) (Finset.mem_univ i))))) (x i)).trans (hx i)
  have hrel (j : Fin m) : ∃ (N' : ℕ) (hN' : N₁ ≤ N'),
      (F.map (homOfLE hN')).hom (g₁ (q (Pi.single j 1))) = 0 := by
    apply exists_map_eq_zero_of_colimit_eq_zero F
    have hq_ker : q (Pi.single j 1) ∈ LinearMap.ker p := hker_eq ▸ LinearMap.mem_range_self _ _
    have hcomp := LinearMap.congr_fun hg₁ (q (Pi.single j 1))
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.mp hq_ker, map_zero] at hcomp
  choose N' hN' hrel_zero using hrel
  let N : ℕ := max N₁ (Finset.univ.sup N')
  have hN₁N : N₁ ≤ N := le_max_left _ _
  let g₂ : (Fin n → R) →ₗ[R] F.obj N := (F.map (homOfLE hN₁N)).hom ∘ₗ g₁
  have hker_le : LinearMap.ker p ≤ LinearMap.ker g₂ := fun v hv ↦ by
    rw [← hker_eq, LinearMap.mem_range] at hv; obtain ⟨w, rfl⟩ := hv
    rw [LinearMap.mem_ker, hdecomp w, map_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [map_smul, map_smul]
    have hcomp : homOfLE hN₁N = homOfLE (hN' j) ≫
        homOfLE ((Finset.le_sup (Finset.mem_univ j)).trans (le_max_right N₁ _)) :=
      Subsingleton.elim _ _
    have hzero : g₂ (q (Pi.single j 1)) = 0 := by
      dsimp only [g₂, LinearMap.comp_apply]
      rw [hcomp, F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hrel_zero j, map_zero]
    rw [hzero, smul_zero]
  let ψ : P →ₗ[R] F.obj N := p.liftOfSurjective hp ⟨g₂, hker_le⟩
  have hψp : ψ ∘ₗ p = g₂ := congrArg Subtype.val ((p.liftOfSurjective hp).left_inv ⟨g₂, hker_le⟩)
  have hlift : (Limits.colimit.ι F N).hom ∘ₗ ψ = φ := LinearMap.ext fun x ↦ by
    obtain ⟨v, rfl⟩ := hp x
    calc (Limits.colimit.ι F N).hom (ψ (p v)) = (Limits.colimit.ι F N).hom (g₂ v) := by
          rw [← LinearMap.comp_apply ψ p, hψp]
      _ = (Limits.colimit.ι F N₁).hom (g₁ v) := LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom (Limits.colimit.w F (homOfLE hN₁N))) (g₁ v)
      _ = φ (p v) := LinearMap.congr_fun hg₁ v
  refine ⟨1, (Finsupp.lsingle (0 : Fin 1) : R →ₗ[R] (Fin 1 →₀ R)) ∘ₗ
    (LinearMap.id : F.obj N →ₗ[R] R) ∘ₗ ψ,
    (Limits.colimit.ι F N).hom ∘ₗ (LinearMap.id : R →ₗ[R] F.obj N) ∘ₗ
      (Finsupp.lapply (0 : Fin 1)), LinearMap.ext fun x ↦ ?_⟩
  change φ x = (Limits.colimit.ι F N).hom (Finsupp.single 0 (ψ x) 0)
  rw [Finsupp.single_eq_same, ← LinearMap.comp_apply _ ψ x, hlift]

private lemma dcc_right_of_colimit_projective {R : Type u} [Ring R]
    (h : ∀ c : ℕ → R,
      let F : ℕ ⥤ ModuleCat.{u} R :=
        CategoryTheory.Functor.ofSequence (fun n ↦ ModuleCat.ofHom (LinearMap.mulRight R (c n)))
      Module.Projective R (Limits.colimit F : ModuleCat.{u} R)) :
    HasDCCPrincipalRightIdeals R := fun a ha ↦ by
  choose c hc using ha
  let F : ℕ ⥤ ModuleCat.{u} R :=
    CategoryTheory.Functor.ofSequence (fun n ↦ ModuleCat.ofHom (LinearMap.mulRight R (c n)))
  let S := ModuleCat.telescopeShortComplex F (Limits.colimit.cocone F)
  have hS := ModuleCat.shortExact_telescopeShortComplex F (Limits.colimit.isColimit F)
  have hproj_colim := h c
  have hproj_pt : Module.Projective R (Limits.colimit.cocone F).pt :=
    Module.Projective.of_equiv'
      (Limits.colimit.isoColimitCocone ⟨_, Limits.colimit.isColimit F⟩).toLinearEquiv
  let e₁ := eqToIso (ModuleCat.telescopeShortComplex_X₁ F (Limits.colimit.cocone F))
  let e₂ := eqToIso (ModuleCat.telescopeShortComplex_X₂ F (Limits.colimit.cocone F))
  let e₃ := eqToIso (ModuleCat.telescopeShortComplex_X₃ F (Limits.colimit.cocone F))
  have hg_surj : Function.Surjective (e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom) :=
    (ConcreteCategory.bijective_of_isIso e₃.hom).2.comp
      (((ModuleCat.epi_iff_surjective S.g).mp hS.epi_g).comp
        (ConcreteCategory.bijective_of_isIso e₂.inv).2)
  obtain ⟨σ₀, hσ₀⟩ := Module.projective_lifting_property
    (e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom) LinearMap.id hg_surj
  let σ : (DirectSum ℕ fun k ↦ F.obj k) →ₗ[R] (DirectSum ℕ fun k ↦ F.obj k) :=
    σ₀ ∘ₗ (e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom)
  have hσ_idem : (e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom) ∘ₗ σ =
      e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom := by
    dsimp [σ]; rw [← LinearMap.comp_assoc, hσ₀, LinearMap.id_comp]
  let oneF (k : ℕ) : F.obj k := (1 : R)
  let e_n (n : ℕ) : DirectSum ℕ (fun k ↦ F.obj k) :=
    DirectSum.lof R ℕ (fun k ↦ F.obj k) n (oneF n)
  have hSf_eq : S.f = e₁.hom ≫ ModuleCat.ofHom (ModuleCat.telescopeDiff F) ≫ e₂.inv :=
    ModuleCat.telescopeShortComplex_f F (Limits.colimit.cocone F)
  have hdg_df (x : DirectSum ℕ fun k ↦ F.obj k) :
      S.g.hom (e₂.inv.hom (ModuleCat.telescopeDiff F x)) = 0 := by
    have hf : ModuleCat.ofHom (ModuleCat.telescopeDiff F) ≫ e₂.inv = e₁.inv ≫ S.f := by
      rw [hSf_eq, Iso.inv_hom_id_assoc]
    have hcomp : ModuleCat.ofHom (ModuleCat.telescopeDiff F) ≫ e₂.inv ≫ S.g = 0 := by
      rw [← Category.assoc, hf, Category.assoc, S.zero, Limits.comp_zero]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp) x
  have hpre (n : ℕ) : ∃ v : DirectSum ℕ (fun k ↦ F.obj k),
      ModuleCat.telescopeDiff F v = e_n n - σ (e_n n) := by
    have hzero : S.g.hom (e₂.inv.hom (e_n n - σ (e_n n))) = 0 := by
      apply (ConcreteCategory.bijective_of_isIso e₃.hom).1
      rw [map_zero]; change (e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom) (e_n n - σ (e_n n)) = 0
      rw [map_sub, sub_eq_zero]; exact (LinearMap.congr_fun hσ_idem (e_n n)).symm
    obtain ⟨y, hy⟩ :=
      (((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact) _).mp hzero
    refine ⟨e₁.hom.hom y, ?_⟩
    have hf : e₁.hom ≫ ModuleCat.ofHom (ModuleCat.telescopeDiff F) = S.f ≫ e₂.hom := by
      rw [hSf_eq, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simpa using (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hf) y).trans
      (congrArg e₂.hom.hom hy)
  choose v hv using hpre
  have hprod_a (n : ℕ) : a n = a 0 * Ideal.leftSeqProd c n := by
    induction n with | zero => simp | succ n ih => rw [hc n, ih, Ideal.leftSeqProd_succ, mul_assoc]
  have hSf_en (n : ℕ) : ModuleCat.telescopeDiff F (e_n n) = e_n n - c n • e_n (n + 1) := by
    change ModuleCat.telescopeDiff F (DirectSum.lof R ℕ (fun k ↦ F.obj k) n (oneF n)) = _
    rw [ModuleCat.telescopeDiff_lof,
      show (F.map (homOfLE (n.le_add_right 1))).hom (oneF n) = c n • oneF (n + 1) by
        rw [CategoryTheory.Functor.ofSequence_map_homOfLE_succ]
        change (1 : R) * c n = c n * (1 : R); rw [one_mul, mul_one], map_smul]
  have hSg_prod (n : ℕ) : S.g.hom (e₂.inv.hom (e_n 0)) =
      Ideal.leftSeqProd c n • S.g.hom (e₂.inv.hom (e_n n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h0 := hdg_df (e_n n)
      rw [hSf_en, map_sub, map_smul, map_sub, map_smul, sub_eq_zero] at h0
      rw [ih, h0, smul_smul, Ideal.leftSeqProd_succ]
  have htele (n : ℕ) :
      ModuleCat.telescopeDiff F (∑ k ∈ Finset.range n, Ideal.leftSeqProd c k • e_n k) =
        e_n 0 - Ideal.leftSeqProd c n • e_n n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih, map_smul, hSf_en, smul_sub, smul_smul,
        Ideal.leftSeqProd_succ]; abel
  have hEq (n : ℕ) : v 0 - Ideal.leftSeqProd c n • v n =
      ∑ k ∈ Finset.range n, Ideal.leftSeqProd c k • e_n k := by
    apply ModuleCat.telescopeDiff_injective F
    rw [map_sub, map_smul, hv 0, hv n, htele n, smul_sub,
      show Ideal.leftSeqProd c n • σ (e_n n) = σ (e_n 0) by
        dsimp only [σ, LinearMap.comp_apply]; rw [← map_smul, ← map_smul, ← hSg_prod n]]; abel
  classical
  let N : ℕ := (v 0).support.sup id + 1
  have hv0N : (v 0 : DirectSum ℕ (fun k ↦ F.obj k)) N = 0 :=
    DFinsupp.notMem_support_iff.mp fun hmem ↦
      by have hle : N ≤ (v 0).support.sup id := Finset.le_sup (f := id) hmem; omega
  let evalN : (DirectSum ℕ fun k ↦ F.obj k) →ₗ[R] R :=
    (LinearMap.id : F.obj N →ₗ[R] R) ∘ₗ DirectSum.component R ℕ _ N
  have hcoord := congrArg evalN (hEq (N + 1))
  have hlhs : evalN (v 0 - Ideal.leftSeqProd c (N + 1) • v (N + 1)) =
      -(Ideal.leftSeqProd c (N + 1) * evalN (v (N + 1))) := by
    rw [map_sub, map_smul, smul_eq_mul, show evalN (v 0) = 0 from hv0N, zero_sub]
  have hrhs : evalN (∑ k ∈ Finset.range (N + 1), Ideal.leftSeqProd c k • e_n k) =
      Ideal.leftSeqProd c N := by
    rw [map_sum, Finset.sum_eq_single N]
    · rw [map_smul, smul_eq_mul, show evalN (e_n N) = 1 by
        change (DirectSum.lof R ℕ (fun k ↦ ↑(F.obj k)) N (oneF N)) N = (1 : R)
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_same], mul_one]
    · intro k _ hkN
      rw [map_smul, smul_eq_mul, show evalN (e_n k) = 0 by
        change (DirectSum.lof R ℕ (fun k ↦ ↑(F.obj k)) k (oneF k)) N = (0 : R)
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hkN.symm]; rfl, mul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hmem
  rw [hlhs, hrhs] at hcoord; refine ⟨N, -(evalN (v (N + 1))), ?_⟩
  rw [hprod_a N, hprod_a (N + 1), ← hcoord, mul_neg, mul_neg, mul_assoc]

private lemma hasDCCPrincipalRightIdeals_of_surjective {R : Type u} {S : Type v}
    [Ring R] [Ring S] {f : R →+* S} (hf : Function.Surjective f)
    (hdcc : HasDCCPrincipalRightIdeals R) : HasDCCPrincipalRightIdeals S := fun b hb ↦ by
  choose c hc using hb; obtain ⟨b₀, hb₀⟩ := hf (b 0); choose cl hcl using fun n ↦ hf (c n)
  let a : ℕ → R := fun n ↦ b₀ * Ideal.leftSeqProd cl n
  have ha_map (n : ℕ) : f (a n) = b n := by
    induction n with
    | zero => simpa [a] using hb₀
    | succ n ih => rw [hc n, ← ih]; simp only [a, Ideal.leftSeqProd_succ, ← mul_assoc, map_mul, hcl]
  obtain ⟨N, d, hN⟩ := hdcc a fun n ↦ ⟨cl n, by simp only [a, Ideal.leftSeqProd_succ, mul_assoc]⟩
  refine ⟨N, f d, ?_⟩
  have hfN : f (a N) = f (a (N + 1) * d) := congrArg f hN
  rwa [ha_map N, map_mul, ha_map (N + 1)] at hfN

private lemma exists_atom_le_of_dcc_left {B : Type u} [Ring B]
    (hdcc : ∀ b : ℕ → B, (∀ n, ∃ c : B, b (n + 1) = c * b n) →
      ∃ N : ℕ, ∃ d : B, b N = d * b (N + 1))
    {I : Ideal B} (hI : I ≠ ⊥) : ∃ m ≤ I, IsAtom m := by
  by_contra hno; push Not at hno
  obtain ⟨x₀, hx₀I, hx₀⟩ := (Submodule.ne_bot_iff I).mp hI
  have hstep : ∀ y ∈ I, y ≠ 0 →
      ∃ z ∈ I, z ≠ 0 ∧ (∃ c : B, z = c * y) ∧ ¬ ∃ d : B, y = d * z := by
    intro y hyI hy0
    have hnot_atom : ¬ IsAtom (Ideal.span ({y} : Set B)) :=
      fun hatom ↦ hno _ ((Ideal.span_singleton_le_iff_mem I).mpr hyI) hatom
    have hne_bot : (Ideal.span ({y} : Set B) : Ideal B) ≠ ⊥ := fun hbot ↦
      hy0 (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self y))
    have hK : ∃ K : Ideal B, K ≠ ⊥ ∧ K < Ideal.span {y} := by
      by_contra hnone; push Not at hnone
      exact hnot_atom ⟨hne_bot, fun K hKlt ↦ by_contra fun hKne ↦ hnone K hKne hKlt⟩
    obtain ⟨K, hKne, hKlt⟩ := hK
    obtain ⟨z, hzK, hz0⟩ := (Submodule.ne_bot_iff K).mp hKne
    have hz_span : z ∈ (Ideal.span ({y} : Set B) : Ideal B) := hKlt.le hzK
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hz_span
    refine ⟨z, (Ideal.span_singleton_le_iff_mem I).mpr hyI hz_span, hz0, ⟨c, hc.symm⟩, ?_⟩
    rintro ⟨d, rfl⟩
    exact hKlt.not_ge ((Ideal.span_singleton_le_iff_mem K).mpr (K.mul_mem_left d hzK))
  let seq : ℕ → {y : B // y ∈ I ∧ y ≠ 0} :=
    Nat.rec ⟨x₀, hx₀I, hx₀⟩ fun _ p ↦
      let h := hstep p.1 p.2.1 p.2.2; ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
  obtain ⟨N, d, hd⟩ := hdcc (fun n ↦ (seq n).1) fun n ↦
    (hstep (seq n).1 (seq n).2.1 (seq n).2.2).choose_spec.2.2.1
  exact (hstep (seq N).1 (seq N).2.1 (seq N).2.2).choose_spec.2.2.2 ⟨d, hd⟩

private lemma brauer_idempotent_of_isAtom {B : Type u} [Ring B]
    (hJ : Ring.jacobson B = ⊥) {m : Ideal B} (hm : IsAtom m) :
    ∃ e : B, IsIdempotentElem e ∧ e ≠ 0 ∧ Ideal.span {e} = m := by
  have hmul : ∃ y ∈ m, ∃ a ∈ m, y * a ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hm_le : m ≤ Ring.jacobson B := fun x hx ↦
      TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun r ↦ ⟨2, by
        rw [pow_two]; exact hzero (r * x) (m.mul_mem_left r hx) (r * x) (m.mul_mem_left r hx)⟩
    rw [hJ, le_bot_iff] at hm_le; exact hm.1 hm_le
  obtain ⟨y, hy, a, ha, hya⟩ := hmul
  let K : Ideal B := Submodule.map (LinearMap.mulRight B a) m
  have hKm : K ≤ m := fun _ hzx ↦ by
    obtain ⟨z, _, rfl⟩ := Submodule.mem_map.mp hzx; exact m.mul_mem_left z ha
  have hKne : K ≠ ⊥ := fun hbot ↦ hya <| by
    have hyK : (LinearMap.mulRight B a) y ∈ K := Submodule.mem_map_of_mem hy
    rw [hbot, Submodule.mem_bot] at hyK; exact hyK
  have hKeq : K = m := (hm.le_iff_eq hKne).mp hKm
  obtain ⟨e, he, hea⟩ := Submodule.mem_map.mp (hKeq.symm ▸ ha)
  change e * a = a at hea
  have ha0 : a ≠ 0 := fun h ↦ by rw [h, mul_zero] at hya; exact hya rfl
  let L : Ideal B := m ⊓ LinearMap.ker (LinearMap.mulRight B a)
  have hLlt : L < m := lt_of_le_of_ne inf_le_left fun heq ↦ ha0 <|
    hea.symm.trans (LinearMap.mem_ker.mp (heq ▸ he : e ∈ L).2)
  have hLbot : L = ⊥ := hm.2 L hLlt
  have he_idem : IsIdempotentElem e := by
    have hdiff : e * e - e ∈ L := ⟨sub_mem (m.mul_mem_left e he) he,
      show (e * e - e) * a = 0 by rw [sub_mul, mul_assoc, hea, hea, sub_self]⟩
    rw [hLbot, Ideal.mem_bot, sub_eq_zero] at hdiff; exact hdiff
  have he0 : e ≠ 0 := fun h ↦ ha0 (by rw [h, zero_mul] at hea; exact hea.symm)
  have hspan_ne : (Ideal.span ({e} : Set B) : Ideal B) ≠ ⊥ := fun hbot ↦
    he0 (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self e))
  exact ⟨e, he_idem, he0, (hm.le_iff_eq hspan_ne).mp ((Ideal.span_singleton_le_iff_mem m).mpr he)⟩

private lemma isSemisimpleRing_of_dcc_left_of_jacobson_bot {B : Type u} [Ring B]
    (hdcc : ∀ b : ℕ → B, (∀ n, ∃ c : B, b (n + 1) = c * b n) →
      ∃ N : ℕ, ∃ d : B, b N = d * b (N + 1))
    (hJ : Ring.jacobson B = ⊥) : IsSemisimpleRing B := by
  let P (u : B) : Prop := IsIdempotentElem u ∧ IsSemisimpleModule B (Ideal.span {u} : Ideal B)
  have hP0 : P 0 := ⟨IsIdempotentElem.zero, (isSemisimpleModule_iff _ _).mpr <| by
    have hsub : Subsingleton (Ideal.span ({(0 : B)} : Set B) : Ideal B) := by
      rw [Ideal.span_singleton_eq_bot.mpr rfl]; infer_instance
    exact Subsingleton.instComplementedLattice⟩
  have hstep : ∀ u : B, P u → u ≠ 1 →
      ∃ u' : B, P u' ∧ (∃ c : B, 1 - u' = c * (1 - u)) ∧ ¬ ∃ d : B, 1 - u = d * (1 - u') := by
    intro u ⟨hu_idem, hu_ss⟩ hu1
    let f : B := 1 - u
    have hf_idem : IsIdempotentElem f := hu_idem.one_sub
    have hIf_ne : (Ideal.span ({f} : Set B) : Ideal B) ≠ ⊥ := fun hbot ↦
      sub_ne_zero.mpr (Ne.symm hu1) (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self f))
    obtain ⟨m, hm_le, hm_atom⟩ := exists_atom_le_of_dcc_left hdcc hIf_ne
    obtain ⟨e', he'_idem, he'0, hm_eq⟩ := brauer_idempotent_of_isAtom hJ hm_atom
    obtain ⟨r, hr⟩ :=
      Ideal.mem_span_singleton'.mp (hm_le (hm_eq ▸ Ideal.mem_span_singleton_self e'))
    have he'u : e' * u = 0 := by
      calc e' * u = r * ((1 - u) * u) := by rw [← hr, mul_assoc]
        _ = 0 := by rw [sub_mul, one_mul, hu_idem.eq, sub_self, mul_zero]
    have he'f : e' * f = e' := by rw [mul_sub, mul_one, he'u, sub_zero]
    let e'' : B := f * e'
    have he''_idem : IsIdempotentElem e'' := show (f * e') * (f * e') = f * e' by
      calc (f * e') * (f * e') = f * (e' * f) * e' := by simp only [mul_assoc]
        _ = f * (e' * e') := by rw [he'f, mul_assoc]
        _ = f * e' := by rw [he'_idem.eq]
    have he''0 : e'' ≠ 0 := fun hzero ↦ he'0 <| by
      have he'eq : e' = u * e' := sub_eq_zero.mp <|
        calc e' - u * e' = (1 - u) * e' := by rw [sub_mul, one_mul]
          _ = 0 := hzero
      calc e' = e' * e' := he'_idem.eq.symm
        _ = (e' * u) * e' := by rw [mul_assoc]; exact congrArg (e' * ·) he'eq
        _ = 0 := by rw [he'u, zero_mul]
    have he''u : e'' * u = 0 := by dsimp [e'']; rw [mul_assoc, he'u, mul_zero]
    have hue'' : u * e'' = 0 := by
      dsimp [e'']; rw [← mul_assoc]; change u * (1 - u) * e' = 0
      rw [mul_sub, mul_one, hu_idem.eq, sub_self, zero_mul]
    have hfe'' : f * e'' = e'' := by dsimp [e'']; rw [← mul_assoc, hf_idem.eq]
    have he''f : e'' * f = e'' := by dsimp [e'']; rw [mul_assoc, he'f]
    have he''e' : e'' * e' = e'' := by dsimp [e'']; rw [mul_assoc, he'_idem.eq]
    have he'e'' : e' * e'' = e' := by dsimp [e'']; rw [← mul_assoc, he'f, he'_idem.eq]
    let eqv : (Ideal.span ({e'} : Set B) : Ideal B) ≃ₗ[B]
        (Ideal.span ({e''} : Set B) : Ideal B) :=
      { toFun := fun x ↦ ⟨x.1 * e'', Ideal.mem_span_singleton'.mpr ⟨x.1, rfl⟩⟩
        map_add' := fun x y ↦ Subtype.ext (add_mul x.1 y.1 e'')
        map_smul' := fun b x ↦ Subtype.ext (mul_assoc b x.1 e'')
        invFun := fun y ↦ ⟨y.1 * e', Ideal.mem_span_singleton'.mpr ⟨y.1, rfl⟩⟩
        left_inv := fun x ↦ Subtype.ext <| by
          obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp x.2
          calc (x.1 * e'') * e' = s * (e' * (e'' * e')) := by rw [← hs]; simp only [mul_assoc]
            _ = x.1 := by rw [he''e', he'e'', hs]
        right_inv := fun y ↦ Subtype.ext <| by
          obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp y.2
          calc (y.1 * e') * e'' = t * (e'' * (e' * e'')) := by rw [← ht]; simp only [mul_assoc]
            _ = y.1 := by rw [he'e'', he''e', ht] }
    have hss_e' : IsSimpleModule B (Ideal.span ({e'} : Set B) : Ideal B) :=
      isSimpleModule_iff_isAtom.mpr (hm_eq ▸ hm_atom)
    have hss_e'' : IsSemisimpleModule B (Ideal.span ({e''} : Set B) : Ideal B) :=
      eqv.isSemisimpleModule_iff.mp inferInstance
    let u' : B := u + e''
    have hu'_idem : IsIdempotentElem u' := show (u + e'') * (u + e'') = u + e'' by
      rw [add_mul, mul_add, mul_add, hu_idem.eq, he''_idem.eq, hue'', he''u, add_zero, zero_add]
    have hspan_eq : (Ideal.span ({u'} : Set B) : Ideal B) =
        (Ideal.span ({u} : Set B) : Ideal B) ⊔ (Ideal.span ({e''} : Set B) : Ideal B) :=
      le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr <| Submodule.add_mem_sup
        (Ideal.mem_span_singleton_self u) (Ideal.mem_span_singleton_self e'')) (sup_le
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨u, by
          dsimp [u']; rw [mul_add, hu_idem.eq, hue'', add_zero]⟩))
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨e'', by
          dsimp [u']; rw [mul_add, he''u, he''_idem.eq, zero_add]⟩)))
    have hu'_ss : IsSemisimpleModule B (Ideal.span ({u'} : Set B) : Ideal B) :=
      (LinearEquiv.ofEq _ _ hspan_eq).isSemisimpleModule_iff.mpr (hu_ss.sup hss_e'')
    refine ⟨u', ⟨hu'_idem, hu'_ss⟩, ⟨1 - e'', ?_⟩, ?_⟩
    · calc 1 - u' = f - e'' * f := by dsimp [u', f]; rw [he''f]; abel
        _ = (1 - e'') * f := by rw [sub_mul, one_mul]
    · rintro ⟨d, hd⟩
      have h0 : f * e'' = 0 := by
        calc f * e'' = (d * (1 - u')) * e'' := by rw [← hd]
          _ = d * ((f - e'') * e'') := by rw [mul_assoc]; dsimp [u', f]; rw [sub_add_eq_sub_sub]
          _ = 0 := by rw [sub_mul, hfe'', he''_idem.eq, sub_self, mul_zero]
      exact he''0 (hfe''.symm.trans h0)
  by_contra hnot_ss
  have hne1 : ∀ u : B, P u → u ≠ 1 := fun u ⟨_, hu_ss⟩ hu1 ↦ hnot_ss <| by
    rw [hu1, Ideal.span_singleton_one] at hu_ss
    exact IsSemisimpleModule.congr Submodule.topEquiv.symm
  let seq : ℕ → {u : B // P u} := Nat.rec ⟨0, hP0⟩ fun _ p ↦
    let h := hstep p.1 p.2 (hne1 p.1 p.2); ⟨h.choose, h.choose_spec.1⟩
  obtain ⟨N, d, hd⟩ := hdcc (fun n ↦ 1 - (seq n).1) fun n ↦
    (hstep (seq n).1 (seq n).2 (hne1 (seq n).1 (seq n).2)).choose_spec.2.1
  exact (hstep (seq N).1 (seq N).2 (hne1 (seq N).1 (seq N).2)).choose_spec.2.2 ⟨d, hd⟩

private lemma semisimple_and_isLeftTNilpotent_of_dcc {R : Type u} [Ring R]
    (hdcc : HasDCCPrincipalRightIdeals R) :
    IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧ (Ring.jacobson R).IsLeftTNilpotent := by
  have hJ : (Ring.jacobson R).IsLeftTNilpotent := fun a ha ↦ by
    let p : ℕ → R := fun n ↦ Ideal.leftSeqProd a n
    obtain ⟨N, r, hr⟩ := hdcc p fun n ↦ ⟨a n, by simp [p]⟩
    have hprod_eq : p N * (1 - a N * r) = 0 := by
      calc p N * (1 - a N * r) = p N - (p N * a N) * r := by rw [mul_sub, mul_one, mul_assoc]
        _ = p N - p N := by rw [← Ideal.leftSeqProd_succ a N, show p (N + 1) * r = p N from hr.symm]
        _ = 0 := sub_self _
    obtain ⟨u, hu_eq⟩ : IsUnit (1 - a N * r) := by
      simpa [sub_eq_add_neg, mul_neg] using
        (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp (ha N) (-r))
    refine ⟨N, ?_⟩
    calc p N = (p N * (1 - a N * r)) * (↑u⁻¹ : R) := by
          rw [mul_assoc, ← hu_eq, u.mul_inv, mul_one]
      _ = 0 := by rw [hprod_eq, zero_mul]
  let Rbar := R ⧸ Ring.jacobson R
  have hdcc_bar : HasDCCPrincipalRightIdeals Rbar :=
    hasDCCPrincipalRightIdeals_of_surjective Ideal.Quotient.mk_surjective hdcc
  let B := Rbarᵐᵒᵖ
  have hdcc_B : ∀ b : ℕ → B, (∀ n, ∃ c : B, b (n + 1) = c * b n) →
      ∃ N : ℕ, ∃ d : B, b N = d * b (N + 1) := fun b hb ↦ by
    choose c hc using hb
    obtain ⟨N, d, hd⟩ := hdcc_bar (fun n ↦ (b n).unop) fun n ↦
      ⟨(c n).unop, by rw [← MulOpposite.unop_mul, ← hc n]⟩
    exact ⟨N, MulOpposite.op d, MulOpposite.unop_injective (by
      rw [MulOpposite.unop_mul, MulOpposite.unop_op]; exact hd)⟩
  have hJB : Ring.jacobson B = ⊥ := eq_bot_iff.mpr fun X hX ↦ Ideal.mem_bot.mpr <| by
    have hmem : X.unop ∈ Ring.jacobson Rbar := TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp hX
    rw [Ring.jacobson_quotient_jacobson R, Ideal.mem_bot] at hmem
    exact MulOpposite.unop_injective (by simpa using hmem)
  exact ⟨isSemisimpleRing_mulOpposite_iff.mp
    (isSemisimpleRing_of_dcc_left_of_jacobson_bot hdcc_B hJB), hJ⟩

private lemma exists_isProjectiveCover_of_semisimple_isLeftTNilpotent {R : Type u} [Ring R]
    (hss : IsSemisimpleRing (R ⧸ Ring.jacobson R))
    (hJ : (Ring.jacobson R).IsLeftTNilpotent)
    (M : Type v) [AddCommGroup M] [Module R M] :
    ∃ (P : Type (max u v)) (_ : AddCommGroup P) (_ : Module R P) (f : P →ₗ[R] M),
      TauCeti.IsProjectiveCover f := by
  classical
  let J := Ring.jacobson R
  have : TauCeti.IsSemiperfectRing R :=
    { isSemisimpleRing := hss
      exists_isIdempotentElem_eq := fun ē hē ↦ exists_isIdempotentElem_eq_of_ker_isNilpotent _
        (fun x hx ↦ hJ.isNil x (Ideal.mk_ker.le hx)) ē
        (RingHom.mem_range.mpr (Ideal.Quotient.mk_surjective ē)) hē }
  obtain ⟨k, c, hc, hloc⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := R)
  have hhead (j : Fin k) :
      IsSimpleModule R ((Ideal.span {c j} : Ideal R) ⧸
        J • (⊤ : Submodule R (Ideal.span {c j} : Ideal R))) := by
    have := hloc j; have := (hc.idem j).isLocalRing_end_of_isLocalRing_corner
    have := (hc.idem j).projective_span_singleton
    have : Module.Finite R (Ideal.span {c j} : Ideal R) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton (c j))
    exact TauCeti.isSimpleModule_quotient_jacobson_smul_top_of_isLocalRing_end
  let Mbar := M ⧸ J • (⊤ : Submodule R M)
  have : IsSemisimpleModule R Mbar := TauCeti.isSemisimpleModule_quotient_smul_top R J M
  obtain ⟨s, eM, _, hs_simple⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R Mbar
  have hcov_simple (m : s) :
      ∃ (j : Fin k) (g : (Ideal.span {c j} : Ideal R) →ₗ[R] m.1),
        Function.Surjective g ∧
          LinearMap.ker g = J • (⊤ : Submodule R (Ideal.span {c j} : Ideal R)) := by
    have := hs_simple m; have := IsSimpleModule.nontrivial R m.1
    obtain ⟨j, g, hg⟩ := hc.exists_surjective_of_isSimpleModule m.1; have := hhead j
    exact ⟨j, g, hg,
      TauCeti.ker_eq_jacobson_smul_top_of_ne_zero (LinearMap.ne_zero_of_surjective hg)⟩
  choose idx g hg hker_g using hcov_simple
  let P : Type (max u v) := Π₀ m : s, ↥(Ideal.span {c (idx m)} : Ideal R)
  have (m : s) : Module.Projective R ↥(Ideal.span {c (idx m)} : Ideal R) :=
    (hc.idem (idx m)).projective_span_singleton
  let Q : Type v := Π₀ m : s, ↥m.1
  let G : P →ₗ[R] Q := DirectSum.toModule R s Q fun m ↦ DirectSum.lof R s (fun a ↦ ↥a.1) m ∘ₗ g m
  have hG_apply (x : P) (m : s) : (G x) m = g m (x m) := by
    induction x using DirectSum.induction_on with
    | zero =>
      rw [map_zero]; change (0 : Q) m = g m ((0 : P) m)
      rw [DFinsupp.zero_apply, DFinsupp.zero_apply, map_zero]
    | of i v =>
      rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.comp_apply,
        DirectSum.lof_eq_of, DirectSum.lof_eq_of]
      rcases eq_or_ne m i with rfl | hmi
      · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hmi, DirectSum.of_eq_of_ne _ _ _ hmi, map_zero]
    | add x y hx hy => rw [map_add, DFinsupp.add_apply, DFinsupp.add_apply, map_add, hx, hy]
  have hG_surj : Function.Surjective G := fun y ↦ by
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero G⟩
    | of m v =>
      obtain ⟨u, hu⟩ := hg m v
      refine ⟨DirectSum.lof R s (fun a ↦ ↥(Ideal.span {c (idx a)} : Ideal R)) m u, ?_⟩
      rw [DirectSum.toModule_lof, LinearMap.comp_apply, hu, DirectSum.lof_eq_of]
    | add y₁ y₂ ih₁ ih₂ =>
      obtain ⟨x₁, hx₁⟩ := ih₁; obtain ⟨x₂, hx₂⟩ := ih₂; exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩
  have hG_ker : LinearMap.ker G ≤ J • (⊤ : Submodule R P) := fun x hx ↦ by
    rw [← DirectSum.sum_support_of x]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    have hxm : x m ∈ LinearMap.ker (g m) := by
      rw [LinearMap.mem_ker, ← hG_apply x m, LinearMap.mem_ker.mp hx, DFinsupp.zero_apply]
    rw [hker_g m] at hxm
    have hmap : DirectSum.of (fun a ↦ ↥(Ideal.span {c (idx a)} : Ideal R)) m (x m) ∈
        Submodule.map (DirectSum.lof R s (fun a ↦ ↥(Ideal.span {c (idx a)} : Ideal R)) m)
          (J • (⊤ : Submodule R (Ideal.span {c (idx m)} : Ideal R))) :=
      ⟨x m, hxm, by rw [DirectSum.lof_eq_of]⟩
    rw [Submodule.map_smul'', Submodule.map_top] at hmap
    exact Submodule.smul_mono le_rfl le_top hmap
  let f₀ : P →ₗ[R] Mbar := eM.symm.toLinearMap ∘ₗ G
  have hf₀ : TauCeti.IsProjectiveCover f₀ :=
    ⟨inferInstance, eM.symm.surjective.comp hG_surj, (hJ.isSuperfluous P).mono <| by
      rw [LinearMap.ker_comp, LinearEquiv.ker]; exact hG_ker⟩
  have hJsuper : TauCeti.IsSuperfluous (LinearMap.ker (J • (⊤ : Submodule R M)).mkQ) := by
    rw [Submodule.ker_mkQ]; exact hJ.isSuperfluous M
  obtain ⟨f, -, hf⟩ := hf₀.exists_lift_of_surjective (Submodule.mkQ_surjective _) hJsuper
  exact ⟨P, inferInstance, inferInstance, f, hf⟩

variable (R : Type u) [Ring R]

/-- **Noncommutative Bass's Theorem P (`TFAE`)**: for any associative unital ring `R : Type u`,
the following four conditions are equivalent:
1. `R` is left perfect (`Ring.IsLeftPerfect R`);
2. `R` satisfies DCC on principal right ideals (`Ring.HasDCCPrincipalRightIdeals R`);
3. every left `R`-module `M : Type u` satisfying `Module.IsFlat R M` is projective;
4. `R ⧸ Ring.jacobson R` is semisimple and `Ring.jacobson R` is left T-nilpotent. -/
theorem isLeftPerfect_ring_tfae :
    List.TFAE [
      IsLeftPerfect R,
      HasDCCPrincipalRightIdeals R,
      ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.IsFlat R M → Module.Projective R M,
      IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧ (Ring.jacobson R).IsLeftTNilpotent] := by
  tfae_have 1 → 3 := fun h M _ _ hM ↦ by
    obtain ⟨_, _, _, _, hf⟩ := h.exists_isProjectiveCover M
    exact projective_of_isFlat_of_isProjectiveCover hM hf
  tfae_have 3 → 2 := fun h ↦ dcc_right_of_colimit_projective fun c ↦
    h _ (isFlat_colimit_of_sequence c)
  tfae_have 2 → 4 := semisimple_and_isLeftTNilpotent_of_dcc
  tfae_have 4 → 1 := fun ⟨hss, hJ⟩ ↦
    ⟨fun M _ _ ↦ exists_isProjectiveCover_of_semisimple_isLeftTNilpotent hss hJ M⟩
  tfae_finish

end BassTheoremP

/-! ### 3. Key corollaries over left perfect rings and non-vacuity witnesses -/

section CorollariesAndWitnesses

universe u v

/-- The radical quotient `R ⧸ Ring.jacobson R` of a left perfect ring is semisimple. -/
theorem IsLeftPerfect.isSemisimpleRing_quotient_jacobson {R : Type u} [Ring R]
    [IsLeftPerfect R] : IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
  have h : IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧ (Ring.jacobson R).IsLeftTNilpotent :=
    ((isLeftPerfect_ring_tfae R).out 1 4).mp ‹IsLeftPerfect R›
  exact h.1

/-- The Jacobson radical `Ring.jacobson R` of a left perfect ring is left T-nilpotent. -/
theorem IsLeftPerfect.isLeftTNilpotent_jacobson {R : Type u} [Ring R] [IsLeftPerfect R] :
    (Ring.jacobson R).IsLeftTNilpotent := by
  have h : IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧ (Ring.jacobson R).IsLeftTNilpotent :=
    ((isLeftPerfect_ring_tfae R).out 1 4).mp ‹IsLeftPerfect R›
  exact h.2

/-- Every left perfect ring satisfies DCC on principal right ideals. -/
theorem IsLeftPerfect.hasDCCPrincipalRightIdeals {R : Type u} [Ring R] [IsLeftPerfect R] :
    HasDCCPrincipalRightIdeals R := ((isLeftPerfect_ring_tfae R).out 1 2).mp ‹IsLeftPerfect R›

/-- Every left `R`-module satisfying `Module.IsFlat R M` over a left perfect ring is projective. -/
theorem IsLeftPerfect.projective_of_isFlat {R : Type u} [Ring R] [IsLeftPerfect R]
    {M : Type u} [AddCommGroup M] [Module R M] (hM : Module.IsFlat R M) :
    Module.Projective R M := by
  have h : ∀ (N : Type u) [AddCommGroup N] [Module R N],
      Module.IsFlat R N → Module.Projective R N :=
    ((isLeftPerfect_ring_tfae R).out 1 3).mp ‹IsLeftPerfect R›
  exact h M hM

/-- **Universe-polymorphic existence of projective covers**: over a left perfect ring `R : Type u`,
every left `R`-module `M : Type v` in an arbitrary universe admits a projective cover in
`Type (max u v)`. -/
theorem IsLeftPerfect.exists_isProjectiveCover_univ {R : Type u} [Ring R] [IsLeftPerfect R]
    (M : Type v) [AddCommGroup M] [Module R M] :
    ∃ (P : Type (max u v)) (_ : AddCommGroup P) (_ : Module R P) (f : P →ₗ[R] M),
      TauCeti.IsProjectiveCover f :=
  exists_isProjectiveCover_of_semisimple_isLeftTNilpotent
    IsLeftPerfect.isSemisimpleRing_quotient_jacobson IsLeftPerfect.isLeftTNilpotent_jacobson M

/-- **Bass's maximal-submodule theorem**: every nontrivial projective left `R`-module over a left
perfect ring `R` contains a maximal submodule (`IsCoatom N`). -/
theorem IsLeftPerfect.exists_coatom_of_projective {R : Type u} [Ring R] [IsLeftPerfect R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Projective R M] [Nontrivial M] :
    ∃ N : Submodule R M, IsCoatom N := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective R M›
  have hnot_J : ∃ x m : M, s m x ∉ Ring.jacobson R := by
    by_contra hall; push Not at hall
    have htop : Ring.jacobson R • (⊤ : Submodule R M) = ⊤ := eq_top_iff.mpr fun m _ ↦ by
      rw [← hs m, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem_smul (hall x m) Submodule.mem_top
    exact not_subsingleton M (IsLeftPerfect.isLeftTNilpotent_jacobson.nakayama htop)
  obtain ⟨x, m, hmx⟩ := hnot_J
  let g : M →ₗ[R] (R ⧸ Ring.jacobson R) := (Ring.jacobson R).mkQ ∘ₗ Finsupp.lapply x ∘ₗ s
  have hgm : g m ≠ 0 := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lapply_apply, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).not.mpr hmx
  have hnt : Nontrivial (LinearMap.range g) :=
    ⟨⟨g m, LinearMap.mem_range_self g m⟩, 0, fun h ↦ hgm (congrArg Subtype.val h)⟩
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := IsLeftPerfect.isSemisimpleRing_quotient_jacobson
  have : IsSemisimpleModule R (R ⧸ Ring.jacobson R) :=
    (Submodule.quotEquivOfEq _ _ (by rw [smul_eq_mul, Ideal.mul_top])).isSemisimpleModule_iff.mp
      (TauCeti.isSemisimpleModule_quotient_smul_top R (Ring.jacobson R) R)
  obtain ⟨K, hK⟩ := IsCoatomic.exists_coatom (Submodule R (LinearMap.range g))
  exact ⟨K.comap g.rangeRestrict, (Submodule.isCoatom_comap_iff g.surjective_rangeRestrict).mpr hK⟩

/-- Noncommutative positive witness: `Matrix (Fin 2) (Fin 2) ℚ` is left perfect and
noncommutative. -/
theorem isLeftPerfect_matrix_two_rat :
    IsLeftPerfect (Matrix (Fin 2) (Fin 2) ℚ) ∧
      ∃ a b : Matrix (Fin 2) (Fin 2) ℚ, a * b ≠ b * a := by
  refine ⟨inferInstance, Matrix.of (fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0),
    Matrix.of (fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0), fun heq ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) heq
  simp [Matrix.mul_apply] at h00

/-- Negative witness: `ℤ` does not satisfy DCC on principal right ideals (via `(2 : ℤ) ^ n`). -/
theorem not_hasDCCPrincipalRightIdeals_int : ¬ HasDCCPrincipalRightIdeals ℤ := by
  intro hdcc
  obtain ⟨N, d, hd⟩ := hdcc (fun n ↦ (2 : ℤ) ^ n) fun n ↦ ⟨2, by rw [pow_succ]⟩
  have h1 : (1 : ℤ) = 2 * d := mul_left_cancel₀ (pow_ne_zero N (by decide : (2 : ℤ) ≠ 0)) <| by
    calc (2 : ℤ) ^ N * 1 = (2 : ℤ) ^ N := mul_one _
      _ = (2 : ℤ) ^ (N + 1) * d := hd
      _ = (2 : ℤ) ^ N * (2 * d) := by rw [pow_succ, mul_assoc]
  omega

end CorollariesAndWitnesses

end Ring
