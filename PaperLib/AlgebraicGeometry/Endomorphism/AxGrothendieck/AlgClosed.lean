module

public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

import PaperLib.AlgebraicGeometry.Endomorphism.AxGrothendieck.DefinableGraph
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Ax–Grothendieck Theorem over Algebraically Closed Fields

This module proves the scheme-theoretic Ax–Grothendieck theorem over an algebraically closed field
`k` via definable-graph Lefschetz transfer (`DefinableGraph.lean`): for a finite-type `k`-scheme
`π : X ⟶ Spec (.of k)` and `k`-endomorphism `f : X ⟶ X`, injectivity on `closedPoints X` is
equivalent to injectivity on `k`-rational points, and implies `UniversallyInjective f`,
`Function.Surjective f`, `Set.BijOn f (closedPoints X) (closedPoints X)`, and bijectivity on
`k`-rational points.

## Main declarations

- `AlgebraicGeometry.injOn_closedPoints_iff_injective_rationalPointMap`
- `AlgebraicGeometry.universallyInjective_of_injective_rationalPointMap`
- `AlgebraicGeometry.bijective_rationalPointMap_of_injective`
- `AlgebraicGeometry.surjective_of_injective_rationalPointMap`
- `AlgebraicGeometry.ax_grothendieck_of_isAlgClosed`
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

namespace AlgebraicGeometry

private lemma exists_basicOpen_polynomial_transition
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)}
    (f : X ⟶ X) (hf : f ≫ π = π)
    {A B : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [CommRing B] [Algebra k B]
    {g : Spec (.of A) ⟶ X}
    (hg : g ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    {h : Spec (.of B) ⟶ X} [IsOpenImmersion h]
    (hh : h ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k B)))
    {m : ℕ} (φB : MvPolynomial (Fin m) k →ₐ[k] B) (hφB : Function.Surjective φB) :
    ∃ (N : ℕ) (d : Fin N → A) (exp : Fin N → Fin m → ℕ) (num : Fin N → Fin m → A),
      (∀ α : A →ₐ[k] k,
        (Spec.map (CommRingCat.ofHom α.toRingHom) ≫ g ≫ f) (IsLocalRing.closedPoint k) ∈
          Set.range h ↔ ∃ ℓ : Fin N, α (d ℓ) ≠ 0) ∧
      (∀ (α : A →ₐ[k] k) (β : B →ₐ[k] k),
        Spec.map (CommRingCat.ofHom α.toRingHom) ≫ g ≫ f =
          Spec.map (CommRingCat.ofHom β.toRingHom) ≫ h ↔
          ∃ ℓ : Fin N, α (d ℓ) ≠ 0 ∧
            ∀ t : Fin m, β (φB (MvPolynomial.X t)) * α (d ℓ) ^ exp ℓ t = α (num ℓ t)) := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let U : TopologicalSpace.Opens (PrimeSpectrum A) :=
    ⟨(g ≫ f) ⁻¹' Set.range h, h.isOpenEmbedding.isOpen_range.preimage (g ≫ f).continuous⟩
  obtain ⟨s, hs⟩ :=
    (TopologicalSpace.NoetherianSpace.isCompact (α := PrimeSpectrum A) U).elim_finite_subcover
      (fun a : {a : A // (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ⊆ U} ↦
        (PrimeSpectrum.basicOpen a.1 : Set (PrimeSpectrum A)))
      (fun a ↦ (PrimeSpectrum.basicOpen a.1).isOpen) fun p hp ↦ by
        obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, hpa, haU⟩ :=
          PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp U.isOpen
        exact Set.mem_iUnion.mpr ⟨⟨a, haU⟩, hpa⟩
  let N := s.card; let eFin : Fin N ≃ s := s.equivFin.symm
  let d : Fin N → A := fun ℓ ↦ (eFin ℓ).1.1
  have hU_eq : (U : Set (PrimeSpectrum A)) =
      ⋃ ℓ : Fin N, (PrimeSpectrum.basicOpen (d ℓ) : Set (PrimeSpectrum A)) :=
    Set.Subset.antisymm
      (fun p hp ↦ by
        obtain ⟨a, ha_eq⟩ := Set.mem_iUnion.mp (hs hp)
        obtain ⟨ha_s, hpa⟩ := Set.mem_iUnion.mp ha_eq
        exact Set.mem_iUnion.mpr ⟨eFin.symm ⟨a, ha_s⟩, by simpa [d] using hpa⟩)
      (Set.iUnion_subset fun ℓ ↦ (eFin ℓ).1.2)
  let pk : Spec (.of k) := IsLocalRing.closedPoint k
  have hpt_mem (α : A →ₐ[k] k) :
      (Spec.map (CommRingCat.ofHom α.toRingHom) ≫ g ≫ f) pk ∈
        Set.range h ↔ ∃ ℓ : Fin N, α (d ℓ) ≠ 0 := by
    let p_k : PrimeSpectrum k := IsLocalRing.closedPoint k
    change PrimeSpectrum.comap α.toRingHom p_k ∈ (U : Set (PrimeSpectrum A)) ↔ _
    rw [hU_eq, Set.mem_iUnion]; refine exists_congr fun ℓ ↦ ?_
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    change α (d ℓ) ∉ IsLocalRing.maximalIdeal k ↔ α (d ℓ) ≠ 0
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  let ι (ℓ : Fin N) : Spec (.of (Localization.Away (d ℓ))) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (d ℓ))))
  have hι_range (ℓ : Fin N) : Set.range ((ι ℓ ≫ g) ≫ f) ⊆ Set.range h := by
    rintro _ ⟨q, rfl⟩; let q' : PrimeSpectrum (Localization.Away (d ℓ)) := q
    exact (eFin ℓ).1.2 <|
      (PrimeSpectrum.localization_away_comap_range (Localization.Away (d ℓ)) (d ℓ)) ▸ ⟨q', rfl⟩
  let ψ (ℓ : Fin N) : B →+* Localization.Away (d ℓ) :=
    (Spec.preimage (IsOpenImmersion.lift h ((ι ℓ ≫ g) ≫ f) (hι_range ℓ))).hom
  have hψ_spec (ℓ : Fin N) : Spec.map (CommRingCat.ofHom (ψ ℓ)) ≫ h = (ι ℓ ≫ g) ≫ f := by
    change Spec.map (Spec.preimage _) ≫ h = _; rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  have hψ_alg (ℓ : Fin N) (c : k) :
      ψ ℓ (algebraMap k B c) = algebraMap A (Localization.Away (d ℓ)) (algebraMap k A c) := by
    have h1 : Spec.map (CommRingCat.ofHom ((ψ ℓ).comp (algebraMap k B))) =
        Spec.map (CommRingCat.ofHom
          ((algebraMap A (Localization.Away (d ℓ))).comp (algebraMap k A))) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hh, ← Category.assoc, hψ_spec,
        Category.assoc, Category.assoc, hf, hg, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congr($(Spec.map_injective h1).hom c)
  let sec (ℓ : Fin N) (t : Fin m) := IsLocalization.Away.sec (d ℓ) (ψ ℓ (φB (MvPolynomial.X t)))
  have hsec (ℓ : Fin N) (t : Fin m) :
      ψ ℓ (φB (MvPolynomial.X t)) *
        algebraMap A (Localization.Away (d ℓ)) (d ℓ) ^ (sec ℓ t).2 =
        algebraMap A (Localization.Away (d ℓ)) (sec ℓ t).1 := by
    rw [← map_pow]; exact IsLocalization.Away.sec_spec (d ℓ) (ψ ℓ (φB (MvPolynomial.X t)))
  let liftLoc {α : A →ₐ[k] k} {ℓ : Fin N} (hαd : α (d ℓ) ≠ 0) : Localization.Away (d ℓ) →+* k :=
    IsLocalization.Away.lift (d ℓ) (isUnit_iff_ne_zero.mpr hαd)
  have hliftLoc_eq {α : A →ₐ[k] k} {ℓ : Fin N} (hαd : α (d ℓ) ≠ 0) (a : A) :
      liftLoc hαd (algebraMap A (Localization.Away (d ℓ)) a) = α a :=
    IsLocalization.Away.lift_eq (d ℓ) (isUnit_iff_ne_zero.mpr hαd) a
  have hSpec_lift {α : A →ₐ[k] k} {ℓ : Fin N} (hαd : α (d ℓ) ≠ 0) :
      Spec.map (CommRingCat.ofHom (liftLoc hαd)) ≫ ι ℓ =
        Spec.map (CommRingCat.ofHom α.toRingHom) := by
    have hring : (liftLoc hαd).comp (algebraMap A (Localization.Away (d ℓ))) = α.toRingHom :=
      RingHom.ext (hliftLoc_eq hαd)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hring]
  refine ⟨N, d, fun ℓ t ↦ (sec ℓ t).2, fun ℓ t ↦ (sec ℓ t).1, hpt_mem,
    fun α β ↦ ⟨fun heq ↦ ?_, fun ⟨ℓ, hαd, hrel⟩ ↦ ?_⟩⟩
  · obtain ⟨ℓ, hαd⟩ := (hpt_mem α).mp <| heq ▸
      ⟨Spec.map (CommRingCat.ofHom β.toRingHom) pk, (Scheme.Hom.comp_apply _ _ _).symm⟩
    refine ⟨ℓ, hαd, fun t ↦ ?_⟩
    have hlift_eq : Spec.map (CommRingCat.ofHom ((liftLoc hαd).comp (ψ ℓ))) =
        Spec.map (CommRingCat.ofHom β.toRingHom) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp]
      exact (cancel_mono h).mp (by rw [Category.assoc, hψ_spec, ← Category.assoc,
        ← Category.assoc, hSpec_lift hαd, Category.assoc, heq])
    have hring_eq : (liftLoc hαd).comp (ψ ℓ) = β.toRingHom :=
      congr($(Spec.map_injective hlift_eq).hom)
    have ht' := congrArg (liftLoc hαd) (hsec ℓ t)
    rw [map_mul, map_pow, hliftLoc_eq hαd, hliftLoc_eq hαd, ← RingHom.comp_apply, hring_eq] at ht'
    exact ht'
  · let αψAlg : B →ₐ[k] k :=
      { toRingHom := (liftLoc hαd).comp (ψ ℓ)
        commutes' c := by
          change liftLoc hαd (ψ ℓ (algebraMap k B c)) = algebraMap k k c
          rw [hψ_alg ℓ c, hliftLoc_eq hαd, AlgHom.commutes] }
    have halg_eq : αψAlg.comp φB = β.comp φB := by
      ext t; change liftLoc hαd (ψ ℓ (φB (MvPolynomial.X t))) = β (φB (MvPolynomial.X t))
      have ht' := congrArg (liftLoc hαd) (hsec ℓ t)
      rw [map_mul, map_pow, hliftLoc_eq hαd, hliftLoc_eq hαd, ← hrel t] at ht'
      exact mul_right_cancel₀ (pow_ne_zero _ hαd) ht'
    have hring_eq : (liftLoc hαd).comp (ψ ℓ) = β.toRingHom := RingHom.ext fun b ↦ by
      obtain ⟨P, rfl⟩ := hφB b; exact DFunLike.congr_fun halg_eq P
    calc Spec.map (CommRingCat.ofHom α.toRingHom) ≫ g ≫ f
      _ = Spec.map (CommRingCat.ofHom (liftLoc hαd)) ≫ ((ι ℓ ≫ g) ≫ f) := by
          rw [← hSpec_lift hαd]; simp only [Category.assoc]
      _ = (Spec.map (CommRingCat.ofHom (liftLoc hαd)) ≫ Spec.map (CommRingCat.ofHom (ψ ℓ))) ≫ h :=
          by rw [← hψ_spec ℓ, ← Category.assoc]
      _ = Spec.map (CommRingCat.ofHom β.toRingHom) ≫ h := by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hring_eq]

private def algHomEquivZeroLocus {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {n : ℕ} (φ : MvPolynomial (Fin n) k →ₐ[k] A) (hφ : Function.Surjective φ) :
    (A →ₐ[k] k) ≃ {v : Fin n → k // ∀ P ∈ RingHom.ker φ, MvPolynomial.eval v P = 0} :=
  Equiv.ofBijective
    (fun α ↦ ⟨fun m ↦ α (φ (MvPolynomial.X m)), fun P hP ↦ by
      have hcomp : (α.comp φ).toRingHom = MvPolynomial.eval (fun m ↦ α (φ (MvPolynomial.X m))) :=
        MvPolynomial.ringHom_ext (fun c ↦ by simp) (fun m ↦ by simp)
      change MvPolynomial.eval _ P = 0
      rw [← hcomp]; change α (φ P) = 0; rw [RingHom.mem_ker.mp hP, map_zero]⟩)
    ⟨fun α β h ↦ by
      have hcomp : α.comp φ = β.comp φ := by ext m; exact congr_fun (congrArg Subtype.val h) m
      ext a; obtain ⟨P, rfl⟩ := hφ a; exact DFunLike.congr_fun hcomp P,
     fun ⟨v, hv⟩ ↦ by
      let e := Ideal.quotientKerAlgEquivOfSurjective hφ
      let liftR := Ideal.Quotient.lift (RingHom.ker φ) (MvPolynomial.eval v) hv
      let liftQ : (MvPolynomial (Fin n) k ⧸ RingHom.ker φ) →ₐ[k] k :=
        { toRingHom := liftR
          commutes' c := (Ideal.Quotient.lift_mk _ _ _).trans (MvPolynomial.eval_C c) }
      refine ⟨liftQ.comp e.symm.toAlgHom, Subtype.ext <| funext fun m ↦ ?_⟩
      change liftR (e.symm (φ (MvPolynomial.X m))) = v m
      have he : e.symm (φ (MvPolynomial.X m)) =
          Ideal.Quotient.mk (RingHom.ker φ) (MvPolynomial.X m) :=
        e.symm_apply_eq.mpr (by simp [e])
      rw [he, Ideal.Quotient.lift_mk, MvPolynomial.eval_X]⟩

private lemma algHomEquivZeroLocus_apply_comp {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {n : ℕ} (φ : MvPolynomial (Fin n) k →ₐ[k] A) (hφ : Function.Surjective φ)
    (α : A →ₐ[k] k) (P : MvPolynomial (Fin n) k) :
    MvPolynomial.eval (algHomEquivZeroLocus φ hφ α).1 P = α (φ P) := by
  have hcomp : MvPolynomial.eval (algHomEquivZeroLocus φ hφ α).1 = (α.comp φ).toRingHom :=
    MvPolynomial.ringHom_ext (fun c ↦ by simp) (fun m ↦ by rw [MvPolynomial.eval_X]; rfl)
  exact DFunLike.congr_fun hcomp P

private lemma algHomEquivZeroLocus_symm_comp {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {n : ℕ} (φ : MvPolynomial (Fin n) k →ₐ[k] A) (hφ : Function.Surjective φ)
    (v : {v : Fin n → k // ∀ P ∈ RingHom.ker φ, MvPolynomial.eval v P = 0})
    (P : MvPolynomial (Fin n) k) :
    (algHomEquivZeroLocus φ hφ).symm v (φ P) = MvPolynomial.eval v.1 P := by
  rw [← algHomEquivZeroLocus_apply_comp φ hφ ((algHomEquivZeroLocus φ hφ).symm v) P,
    Equiv.apply_symm_apply]

private lemma exists_finite_affine_open_cover_of_compact
    {k : Type u} [Field k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    [LocallyOfFiniteType π] [CompactSpace X] :
    ∃ (r : ℕ) (A : Fin r → Type u) (_ : ∀ i, CommRing (A i))
      (_ : ∀ i, Algebra k (A i)) (_ : ∀ i, Algebra.FiniteType k (A i))
      (g : ∀ i, Spec (.of (A i)) ⟶ X) (_ : ∀ i, IsOpenImmersion (g i)),
      (∀ i, g i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i)))) ∧
      (∀ x : X, ∃ i : Fin r, x ∈ Set.range (g i)) := by
  classical
  choose R_ch g_ch hg_ch y_ch φ_ch hφ_ch hgy_ch hft_ch using π.exists_isOpenImmersion_finiteType
  obtain ⟨s_cov, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Set.range (g_ch x)) (fun x ↦ (g_ch x).isOpenEmbedding.isOpen_range)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, y_ch x, hgy_ch x⟩)
  let eCov : Fin s_cov.card ≃ s_cov := s_cov.equivFin.symm
  let RC (i : Fin s_cov.card) : CommRingCat.{u} := R_ch (eCov i).1; let A (i : _) : Type u := RC i
  let instCR (i : Fin s_cov.card) : CommRing (A i) := inferInstanceAs (CommRing (RC i))
  let instAlg (i : Fin s_cov.card) : @Algebra k (A i) _ (instCR i).toSemiring :=
    (φ_ch (eCov i).1).hom.toAlgebra
  refine ⟨s_cov.card, A, instCR, instAlg, fun i ↦ hft_ch (eCov i).1,
    fun i ↦ g_ch (eCov i).1, fun i ↦ hg_ch (eCov i).1, fun i ↦ (hφ_ch (eCov i).1).symm,
    fun x ↦ ?_⟩
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hs_cov (Set.mem_univ x))
  obtain ⟨hz_s, hx_range⟩ := Set.mem_iUnion.mp hz
  let i : Fin s_cov.card := eCov.symm ⟨z, hz_s⟩
  have heq : (eCov i).1 = z := congrArg Subtype.val (eCov.apply_symm_apply ⟨z, hz_s⟩)
  exact ⟨i, (congrArg (fun w ↦ Set.range (g_ch w)) heq).symm ▸ hx_range⟩

private lemma surjective_rationalPointMap_of_injective_aux
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    [LocallyOfFiniteType π] [CompactSpace X] {f : X ⟶ X} (hf : f ≫ π = π)
    (hinj : Function.Injective (Scheme.Hom.RationalPoint.map hf (L := k))) :
    Function.Surjective (Scheme.Hom.RationalPoint.map hf (L := k)) := by
  classical
  let _ := FirstOrder.Ring.compatibleRingOfRing k
  obtain ⟨r, A, _, _, _, g, _, hg_comp, hcov⟩ := exists_finite_affine_open_cover_of_compact π
  have hpres (i : Fin r) : ∃ (n : ℕ) (φ : MvPolynomial (Fin n) k →ₐ[k] A i),
      Function.Surjective φ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp inferInstance
  choose n φ hφ using hpres
  let liftP (i : Fin r) (a : A i) : MvPolynomial (Fin (n i)) k := (hφ i a).choose
  have hliftP (i : Fin r) (a : A i) : φ i (liftP i a) = a := (hφ i a).choose_spec
  choose Nov dov _ _ hov_mem _ using fun i t ↦
    exists_basicOpen_polynomial_transition (𝟙 X) (Category.id_comp π)
      (hg_comp i) (hg_comp t) (φ t) (hφ t)
  choose Ntr dtr exptr numtr _ htr_eq using fun i j ↦
    exists_basicOpen_polynomial_transition f hf (hg_comp i) (hg_comp j) (φ j) (hφ j)
  let ι := Fin r ⊕ Σ i : Fin r, Fin (n i); let pk : Spec (.of k) := IsLocalRing.closedPoint k
  let coord (i : Fin r) (w : ι → k) : Fin (n i) → k := fun m ↦ w (Sum.inr ⟨i, m⟩)
  let I_ker (i : Fin r) : Ideal (MvPolynomial (Fin (n i)) k) := RingHom.ker (φ i)
  let Pov (i t : Fin r) (ℓ : Fin (Nov i t)) := liftP i (dov i t ℓ)
  let Pd (i j : Fin r) (ℓ : Fin (Ntr i j)) := liftP i (dtr i j ℓ)
  let Pnum (i j : Fin r) (ℓ : Fin (Ntr i j)) (m : Fin (n j)) := liftP i (numtr i j ℓ m)
  let S_i (i : Fin r) : Set (ι → k) := chartStratumAt I_ker Pov id i
  let Rel : Set ((ι ⊕ ι) → k) :=
    ⋃ p : Fin r × Fin r, chartRelPair I_ker Pov Pd exptr Pnum p.1 p.2
  have hSi_disj {i j : Fin r} {w : ι → k} (hi : w ∈ S_i i) (hj : w ∈ S_i j) : i = j := by
    by_contra hij
    have hi1 : w (Sum.inl i) = 1 := by simpa using (mem_chartStratumAt.mp hi).1 i
    exact one_ne_zero (hi1.symm.trans (by simpa [hij] using (mem_chartStratumAt.mp hj).1 i))
  let decAlg (i : Fin r) (w : ι → k)
      (hz : ∀ P ∈ I_ker i, MvPolynomial.eval (coord i w) P = 0) : A i →ₐ[k] k :=
    (algHomEquivZeroLocus (φ i) (hφ i)).symm ⟨coord i w, hz⟩
  let decPt (i : Fin r) (w : ι → k)
      (hz : ∀ P ∈ I_ker i, MvPolynomial.eval (coord i w) P = 0) : π.RationalPoint k :=
    .mk (Spec.map (CommRingCat.ofHom (decAlg i w hz).toRingHom) ≫ g i) <| by
      rw [Category.assoc, hg_comp i, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; exact AlgHom.comp_algebraMap (decAlg i w hz)
  have hdecAlg_apply (i : Fin r) (w : ι → k)
      (hz : ∀ P ∈ I_ker i, MvPolynomial.eval (coord i w) P = 0) (a : A i) :
      decAlg i w hz a = MvPolynomial.eval (coord i w) (liftP i a) := by
    conv_lhs => rw [← hliftP i a]
    exact algHomEquivZeroLocus_symm_comp (φ i) (hφ i) ⟨coord i w, hz⟩ (liftP i a)
  let memSet (x : π.RationalPoint k) : Finset (Fin r) :=
    Finset.univ.filter fun i : Fin r ↦ x.hom pk ∈ Set.range (g i)
  have hmemSet_ne (x : π.RationalPoint k) : (memSet x).Nonempty := by
    obtain ⟨i, hi⟩ := hcov (x.hom pk)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let chartIdx (x : π.RationalPoint k) : Fin r := (memSet x).min' (hmemSet_ne x)
  have hchart_mem (x : π.RationalPoint k) : x.hom pk ∈ Set.range (g (chartIdx x)) :=
    (Finset.mem_filter.mp (Finset.min'_mem (memSet x) (hmemSet_ne x))).2
  have hchart_min (x : π.RationalPoint k) {t : Fin r} (ht : t < chartIdx x) :
      x.hom pk ∉ Set.range (g t) := fun hmem ↦
    not_le_of_gt ht (Finset.min'_le (memSet x) t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hmem⟩))
  have hchart_lift (x : π.RationalPoint k) :
      ∃ α : A (chartIdx x) →ₐ[k] k,
        Spec.map (CommRingCat.ofHom α.toRingHom) ≫ g (chartIdx x) = x.hom := by
    obtain ⟨z, hz⟩ :=
      (Scheme.Hom.exists_lift_of_isPreimmersion (g (chartIdx x)) x.hom).mpr (hchart_mem x)
    let z_rp : (Spec.map (CommRingCat.ofHom (algebraMap k (A (chartIdx x))))).RationalPoint k :=
      .mk z (by rw [← hg_comp (chartIdx x), ← Category.assoc, hz, x.comp_eq])
    exact ⟨Scheme.Hom.rationalPointSpecEquivAlgHom z_rp,
      (congrArg (· ≫ g (chartIdx x))
        (Scheme.Hom.specMap_rationalPointSpecEquivAlgHom z_rp)).trans hz⟩
  choose chartAlg hchartAlg using hchart_lift
  let encPair (i : Fin r) (α : A i →ₐ[k] k) : ι → k :=
    Sum.elim (fun j ↦ if j = i then 1 else 0)
      (fun ⟨j, m⟩ ↦ if h : j = i then α (φ i (MvPolynomial.X (h ▸ m))) else 0)
  have hencPair_coord (i : Fin r) (α : A i →ₐ[k] k) :
      coord i (encPair i α) = (algHomEquivZeroLocus (φ i) (hφ i) α).1 := by
    ext m; simp only [coord, encPair, Sum.elim_inr, ↓reduceDIte]; rfl
  let enc (x : π.RationalPoint k) : ι → k := encPair (chartIdx x) (chartAlg x)
  have henc_mem_Si (x : π.RationalPoint k) : enc x ∈ S_i (chartIdx x) := by
    refine mem_chartStratumAt.mpr
      ⟨fun j ↦ by simp [enc, encPair], fun ⟨j, m⟩ hj ↦ by simp [enc, encPair, hj], ?_, ?_⟩
    · intro P hP
      change MvPolynomial.eval (coord (chartIdx x) (encPair (chartIdx x) (chartAlg x))) P = 0
      rw [hencPair_coord]
      exact (algHomEquivZeroLocus (φ (chartIdx x)) (hφ (chartIdx x)) (chartAlg x)).2 P hP
    · intro t ht ℓ
      change MvPolynomial.eval (coord (chartIdx x) (encPair (chartIdx x) (chartAlg x))) _ = 0
      rw [hencPair_coord, algHomEquivZeroLocus_apply_comp, hliftP]
      by_contra hne
      have hmem_t := (hov_mem (chartIdx x) t (chartAlg x)).mpr ⟨ℓ, hne⟩
      rw [Category.comp_id, hchartAlg x] at hmem_t; exact hchart_min x ht hmem_t
  have hdec_enc (x : π.RationalPoint k) :
      decPt (chartIdx x) (enc x) (mem_chartStratumAt.mp (henc_mem_Si x)).2.2.1 = x := by
    have halg : decAlg (chartIdx x) (enc x) (mem_chartStratumAt.mp (henc_mem_Si x)).2.2.1 =
        chartAlg x := by
      ext a; rw [hdecAlg_apply]
      change MvPolynomial.eval (coord (chartIdx x) (encPair (chartIdx x) (chartAlg x))) _ = _
      rw [hencPair_coord, algHomEquivZeroLocus_apply_comp, hliftP]
    ext; change Spec.map (CommRingCat.ofHom (decAlg (chartIdx x) (enc x) _).toRingHom) ≫
      g (chartIdx x) = x.hom
    rw [halg, hchartAlg x]
  have henc_dec (i : Fin r) {w : ι → k} (hw : w ∈ S_i i) :
      enc (decPt i w (mem_chartStratumAt.mp hw).2.2.1) = w := by
    have hw' := mem_chartStratumAt.mp hw
    set pt := decPt i w hw'.2.2.1
    have hidx : chartIdx pt = i := le_antisymm
      (Finset.min'_le (memSet pt) i <| Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        ⟨Spec.map (CommRingCat.ofHom (decAlg i w hw'.2.2.1).toRingHom) pk,
          (Scheme.Hom.comp_apply _ _ _).symm⟩⟩)
      (by
        by_contra hlt; push Not at hlt
        have hmem_pt : (Spec.map (CommRingCat.ofHom (decAlg i w hw'.2.2.1).toRingHom) ≫
            g i ≫ 𝟙 X) pk ∈ Set.range (g (chartIdx pt)) := by
          rw [Category.comp_id]; exact hchart_mem pt
        obtain ⟨ℓ, hne⟩ := (hov_mem i (chartIdx pt) (decAlg i w hw'.2.2.1)).mp hmem_pt
        rw [hdecAlg_apply] at hne; exact hne (hw'.2.2.2 _ hlt ℓ))
    have henc_eq : enc pt = encPair i (decAlg i w hw'.2.2.1) := by
      have hgen : ∀ (i' : Fin r) (α' : A i' →ₐ[k] k), i' = i →
          Spec.map (CommRingCat.ofHom α'.toRingHom) ≫ g i' =
            Spec.map (CommRingCat.ofHom (decAlg i w hw'.2.2.1).toRingHom) ≫ g i →
          encPair i' α' = encPair i (decAlg i w hw'.2.2.1) := by
        rintro i' α' rfl hsp; congr 1
        have hmap := (cancel_mono (g i')).mp hsp
        ext a; exact congr($(Spec.map_injective hmap).hom a)
      exact hgen (chartIdx pt) (chartAlg pt) hidx (hchartAlg pt)
    rw [henc_eq]; ext (j | ⟨j, m⟩)
    · exact (hw'.1 j).symm
    · simp only [encPair, Sum.elim_inr]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceDIte]
        change (algHomEquivZeroLocus (φ j) (hφ j) (decAlg j w hw'.2.2.1)).1 m = coord j w m
        rw [Equiv.apply_symm_apply]
      · simp only [hji, ↓reduceDIte]; exact (hw'.2.1 ⟨j, m⟩ hji).symm
  have hRel_iff {i j : Fin r} {w₁ w₂ : ι → k} (hw₁ : w₁ ∈ S_i i) (hw₂ : w₂ ∈ S_i j) :
      Sum.elim w₁ w₂ ∈ Rel ↔
        Scheme.Hom.RationalPoint.map hf (decPt i w₁ (mem_chartStratumAt.mp hw₁).2.2.1) =
          decPt j w₂ (mem_chartStratumAt.mp hw₂).2.2.1 := by
    have hw₁' := mem_chartStratumAt.mp hw₁
    have hw₂' := mem_chartStratumAt.mp hw₂
    constructor
    · intro hmem
      obtain ⟨⟨i', j'⟩, hmem_ij⟩ := Set.mem_iUnion.mp hmem
      obtain ⟨h1', h2', ⟨ℓ, hne, hrel⟩⟩ := mem_chartRelPair.mp hmem_ij
      obtain rfl : i' = i := hSi_disj (mem_chartStratumAt.mpr (mem_chartStratumAt.mp h1')) hw₁
      obtain rfl : j' = j := hSi_disj (mem_chartStratumAt.mpr (mem_chartStratumAt.mp h2')) hw₂
      ext; rw [Scheme.Hom.RationalPoint.map_hom]
      change (Spec.map (CommRingCat.ofHom (decAlg i' w₁ hw₁'.2.2.1).toRingHom) ≫ g i') ≫ f =
        Spec.map (CommRingCat.ofHom (decAlg j' w₂ hw₂'.2.2.1).toRingHom) ≫ g j'
      rw [Category.assoc]
      refine (htr_eq i' j' (decAlg i' w₁ hw₁'.2.2.1) (decAlg j' w₂ hw₂'.2.2.1)).mpr
        ⟨ℓ, by rw [hdecAlg_apply]; exact hne, fun m ↦ ?_⟩
      rw [hdecAlg_apply i' w₁ hw₁'.2.2.1, hdecAlg_apply i' w₁ hw₁'.2.2.1,
        algHomEquivZeroLocus_symm_comp, MvPolynomial.eval_X]
      exact hrel m
    · intro hmap
      refine Set.mem_iUnion.mpr ⟨(i, j), mem_chartRelPair.mpr
        ⟨mem_chartStratumAt.mpr hw₁', mem_chartStratumAt.mpr hw₂', ?_⟩⟩
      have hspec : Spec.map (CommRingCat.ofHom (decAlg i w₁ hw₁'.2.2.1).toRingHom) ≫ g i ≫ f =
          Spec.map (CommRingCat.ofHom (decAlg j w₂ hw₂'.2.2.1).toRingHom) ≫ g j := by
        have hhom := congrArg Scheme.Hom.RationalPoint.hom hmap
        rw [Scheme.Hom.RationalPoint.map_hom] at hhom
        exact (Category.assoc _ _ _).symm.trans hhom
      obtain ⟨ℓ, hne, hrel⟩ :=
        (htr_eq i j (decAlg i w₁ hw₁'.2.2.1) (decAlg j w₂ hw₂'.2.2.1)).mp hspec
      refine ⟨ℓ, ?_, fun m ↦ ?_⟩
      · change MvPolynomial.eval (coord i w₁) (Pd i j ℓ) ≠ 0; rwa [← hdecAlg_apply i w₁ hw₁'.2.2.1]
      · change coord j w₂ m * MvPolynomial.eval (coord i w₁) (Pd i j ℓ) ^ exptr i j ℓ m =
          MvPolynomial.eval (coord i w₁) (Pnum i j ℓ m)
        rw [← hdecAlg_apply i w₁ hw₁'.2.2.1, ← hdecAlg_apply i w₁ hw₁'.2.2.1]
        have hβ : decAlg j w₂ hw₂'.2.2.1 (φ j (MvPolynomial.X m)) = coord j w₂ m := by
          rw [algHomEquivZeroLocus_symm_comp, MvPolynomial.eval_X]
        rw [← hβ]; exact hrel m
  have hsurj_rel := ax_grothendieck_of_definable_graph Rel
    (Set.definable_iUnion_of_finite fun p ↦ definable_chartRelPair I_ker Pov Pd exptr Pnum p.1 p.2)
    (fun w₁ w₂ h₁₂ ↦ by
      obtain ⟨⟨i, j⟩, hij⟩ := Set.mem_iUnion.mp h₁₂
      have hj : w₂ ∈ S_i j :=
        mem_chartStratumAt.mpr (mem_chartStratumAt.mp (mem_chartRelPair.mp hij).2.1)
      let z := Scheme.Hom.RationalPoint.map hf (decPt j w₂ (mem_chartStratumAt.mp hj).2.2.1)
      exact ⟨enc z, (hRel_iff hj (henc_mem_Si z)).mpr (hdec_enc z).symm⟩)
    (fun w w₁ w₂ h₁ h₂ ↦ by
      obtain ⟨⟨i₁, j₁⟩, h₁_ij⟩ := Set.mem_iUnion.mp h₁
      obtain ⟨⟨i₂, j₂⟩, h₂_ij⟩ := Set.mem_iUnion.mp h₂
      have hi₁ : w ∈ S_i i₁ :=
        mem_chartStratumAt.mpr (mem_chartStratumAt.mp (mem_chartRelPair.mp h₁_ij).1)
      have hj₁ : w₁ ∈ S_i j₁ :=
        mem_chartStratumAt.mpr (mem_chartStratumAt.mp (mem_chartRelPair.mp h₁_ij).2.1)
      have hi₂ : w ∈ S_i i₂ :=
        mem_chartStratumAt.mpr (mem_chartStratumAt.mp (mem_chartRelPair.mp h₂_ij).1)
      have hj₂ : w₂ ∈ S_i j₂ :=
        mem_chartStratumAt.mpr (mem_chartStratumAt.mp (mem_chartRelPair.mp h₂_ij).2.1)
      obtain rfl : i₁ = i₂ := hSi_disj hi₁ hi₂
      have hpt_eq := ((hRel_iff hi₁ hj₁).mp h₁).symm.trans ((hRel_iff hi₁ hj₂).mp h₂)
      rw [← henc_dec j₁ hj₁, ← henc_dec j₂ hj₂, hpt_eq])
    (fun w₁ w₂ w h₁ h₂ ↦ by
      obtain ⟨⟨i₁, j₁⟩, h₁_ij⟩ := Set.mem_iUnion.mp h₁
      obtain ⟨⟨i₂, j₂⟩, h₂_ij⟩ := Set.mem_iUnion.mp h₂
      have hi₁ : w₁ ∈ S_i i₁ :=
        mem_chartStratumAt.mpr (mem_chartStratumAt.mp (mem_chartRelPair.mp h₁_ij).1)
      have hj₁ : w ∈ S_i j₁ :=
        mem_chartStratumAt.mpr (mem_chartStratumAt.mp (mem_chartRelPair.mp h₁_ij).2.1)
      have hi₂ : w₂ ∈ S_i i₂ :=
        mem_chartStratumAt.mpr (mem_chartStratumAt.mp (mem_chartRelPair.mp h₂_ij).1)
      have hj₂ : w ∈ S_i j₂ :=
        mem_chartStratumAt.mpr (mem_chartStratumAt.mp (mem_chartRelPair.mp h₂_ij).2.1)
      obtain rfl : j₁ = j₂ := hSi_disj hj₁ hj₂
      have hpt_eq := hinj (((hRel_iff hi₁ hj₁).mp h₁).trans ((hRel_iff hi₂ hj₁).mp h₂).symm)
      rw [← henc_dec i₁ hi₁, ← henc_dec i₂ hi₂, hpt_eq])
  intro y
  let fy := Scheme.Hom.RationalPoint.map hf y
  have hyz : Sum.elim (enc y) (enc fy) ∈ Rel :=
    (hRel_iff (henc_mem_Si y) (henc_mem_Si fy)).mpr (by rw [hdec_enc, hdec_enc])
  obtain ⟨w, hwRel⟩ := hsurj_rel (enc y) (enc fy) hyz
  obtain ⟨⟨i, j⟩, hij⟩ := Set.mem_iUnion.mp hwRel
  have hi : w ∈ S_i i :=
    mem_chartStratumAt.mpr (mem_chartStratumAt.mp (mem_chartRelPair.mp hij).1)
  exact ⟨decPt i w (mem_chartStratumAt.mp hi).2.2.1,
    ((hRel_iff hi (henc_mem_Si y)).mp hwRel).trans (hdec_enc y)⟩

private lemma specMap_algebraMap_self (k : Type u) [CommRing k] :
    Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := by
  change Spec.map (𝟙 (CommRingCat.of k)) = _; exact Spec.map_id _

/-- Over an algebraically closed field $k$, for any locally finite-type $k$-scheme
$\pi : X \to \mathrm{Spec}(k)$ and $k$-endomorphism $f : X \to X$ ($f \gg \pi = \pi$), the
restriction of $f$ to $\mathrm{closedPoints}(X)$ is injective if and only if the induced map
`Scheme.Hom.RationalPoint.map hf` on $k$-rational points $X(k) \to X(k)$ is injective. -/
theorem injOn_closedPoints_iff_injective_rationalPointMap
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    [LocallyOfFiniteType π] {f : X ⟶ X} (hf : f ≫ π = π) :
    (closedPoints X).InjOn f ↔
      Function.Injective (Scheme.Hom.RationalPoint.map hf (L := k)) := by
  let pk : Spec (.of k) := IsLocalRing.closedPoint k
  have hid := specMap_algebraMap_self k
  constructor
  · intro hinj x y hxy
    apply Scheme.Hom.RationalPoint.eq_iff_closedPoint_eq.mpr
    have hx_cl : x.hom pk ∈ closedPoints X := by
      simpa [pk, pointEquivClosedPoint_apply_coe] using
        ((pointEquivClosedPoint π) ⟨x.hom, x.comp_eq.trans hid⟩).2
    have hy_cl : y.hom pk ∈ closedPoints X := by
      simpa [pk, pointEquivClosedPoint_apply_coe] using
        ((pointEquivClosedPoint π) ⟨y.hom, y.comp_eq.trans hid⟩).2
    refine hinj hx_cl hy_cl ?_
    simpa only [Scheme.Hom.RationalPoint.map_hom, Scheme.Hom.comp_apply] using
      congrArg (fun z : π.RationalPoint k ↦ z.hom pk) hxy
  · intro hinj x hx y hy hfxy
    let px : π.RationalPoint k :=
      .mk (pointOfClosedPoint π x hx) ((pointOfClosedPoint_comp π x hx).trans hid.symm)
    let py : π.RationalPoint k :=
      .mk (pointOfClosedPoint π y hy) ((pointOfClosedPoint_comp π y hy).trans hid.symm)
    have hmap : Scheme.Hom.RationalPoint.map hf px = Scheme.Hom.RationalPoint.map hf py := by
      apply Scheme.Hom.RationalPoint.eq_iff_closedPoint_eq.mpr
      rw [Scheme.Hom.RationalPoint.map_hom, Scheme.Hom.RationalPoint.map_hom]
      change (pointOfClosedPoint π x hx ≫ f) pk = (pointOfClosedPoint π y hy ≫ f) pk
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
        pointOfClosedPoint_apply π x hx pk, pointOfClosedPoint_apply π y hy pk, hfxy]
    have hpxy : (pointOfClosedPoint π x hx) pk = (pointOfClosedPoint π y hy) pk :=
      congrArg (fun z : π.RationalPoint k ↦ z.hom pk) (hinj hmap)
    rwa [pointOfClosedPoint_apply π x hx pk, pointOfClosedPoint_apply π y hy pk] at hpxy

/-- Over an algebraically closed field $k$, if $\pi : X \to \mathrm{Spec}(k)$ is of finite type
(`[LocallyOfFiniteType π] [CompactSpace X]`) and $f : X \to X$ ($f \gg \pi = \pi$) is injective on
$k$-rational points, then $f$ is universally injective. -/
theorem universallyInjective_of_injective_rationalPointMap
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    [LocallyOfFiniteType π] [CompactSpace X] {f : X ⟶ X} (hf : f ≫ π = π)
    (hinj : Function.Injective (Scheme.Hom.RationalPoint.map hf (L := k))) :
    UniversallyInjective f := by
  have : LocallyOfFiniteType (f ≫ π) := hf.symm ▸ inferInstance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f π
  have : IsLocallyNoetherian (Spec (.of k)) :=
    (isLocallyNoetherian_Spec (R := .of k)).mpr inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNoetherian X := {}; have : QuasiCompact f := inferInstance
  have : CompactSpace ↥(pullback f f) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst f f)
  have : LocallyOfFiniteType (pullback.diagonal f ≫ (pullback.fst f f ≫ π)) := by
    rw [← Category.assoc, pullback.diagonal_fst]; infer_instance
  rw [UniversallyInjective.iff_diagonal, surjective_iff,
    (pullback.diagonal f).surjective_iff_forall_rationalPoint (pullback.fst f f ≫ π)]
  intro p hp
  have hid := specMap_algebraMap_self k
  let q₁ : π.RationalPoint k :=
    .mk (p ≫ pullback.fst f f) ((Category.assoc _ _ _).trans (hp.trans hid.symm))
  let q₂ : π.RationalPoint k :=
    .mk (p ≫ pullback.snd f f) <| by
      have hsnd : pullback.snd f f ≫ π = pullback.fst f f ≫ π := by
        rw [← hf, ← Category.assoc, ← Category.assoc, pullback.condition]
      rw [Category.assoc, hsnd, hp, hid]
  have hp_eq : p ≫ pullback.fst f f = p ≫ pullback.snd f f :=
    congrArg Scheme.Hom.RationalPoint.hom <| @hinj q₁ q₂ <| by
      ext; rw [Scheme.Hom.RationalPoint.map_hom, Scheme.Hom.RationalPoint.map_hom]
      change (p ≫ pullback.fst f f) ≫ f = (p ≫ pullback.snd f f) ≫ f
      rw [Category.assoc, Category.assoc, pullback.condition]
  refine ⟨p ≫ pullback.fst f f, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
  · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, hp_eq]

/-- Over an algebraically closed field $k$, if $\pi : X \to \mathrm{Spec}(k)$ is of finite type
(`[LocallyOfFiniteType π] [CompactSpace X]`) and $f : X \to X$ ($f \gg \pi = \pi$) is injective on
$k$-rational points, then the induced map `Scheme.Hom.RationalPoint.map hf` on $k$-rational points
is bijective. -/
theorem bijective_rationalPointMap_of_injective
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    [LocallyOfFiniteType π] [CompactSpace X] {f : X ⟶ X} (hf : f ≫ π = π)
    (hinj : Function.Injective (Scheme.Hom.RationalPoint.map hf (L := k))) :
    Function.Bijective (Scheme.Hom.RationalPoint.map hf (L := k)) :=
  ⟨hinj, surjective_rationalPointMap_of_injective_aux π hf hinj⟩

/-- Over an algebraically closed field $k$, if $\pi : X \to \mathrm{Spec}(k)$ is of finite type
(`[LocallyOfFiniteType π] [CompactSpace X]`) and $f : X \to X$ ($f \gg \pi = \pi$) is injective on
$k$-rational points, then $f$ is surjective on all scheme points of $X$. -/
theorem surjective_of_injective_rationalPointMap
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    [LocallyOfFiniteType π] [CompactSpace X] {f : X ⟶ X} (hf : f ≫ π = π)
    (hinj : Function.Injective (Scheme.Hom.RationalPoint.map hf (L := k))) :
    Function.Surjective f := by
  have : LocallyOfFiniteType (f ≫ π) := hf.symm ▸ inferInstance
  have : IsLocallyNoetherian (Spec (.of k)) :=
    (isLocallyNoetherian_Spec (R := .of k)).mpr inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNoetherian X := {}
  rw [f.surjective_iff_forall_rationalPoint π]
  intro p hp
  obtain ⟨q, hq⟩ := surjective_rationalPointMap_of_injective_aux π hf hinj
    (.mk p (hp.trans (specMap_algebraMap_self k).symm))
  have hhom := congrArg Scheme.Hom.RationalPoint.hom hq
  rw [Scheme.Hom.RationalPoint.map_hom, Scheme.Hom.RationalPoint.mk_hom] at hhom
  exact ⟨q.hom, hhom⟩

/-- **Scheme-theoretic Ax–Grothendieck theorem over algebraically closed fields**: let $k$ be an
algebraically closed field, let $\pi : X \to \mathrm{Spec}(k)$ be a scheme of finite type over $k$
(`[LocallyOfFiniteType π] [CompactSpace X]`), and let $f : X \to X$ be a $k$-endomorphism
($f \gg \pi = \pi$). If $f$ is injective on $\mathrm{closedPoints}(X)$ (equivalently, injective on
$k$-rational points via `injOn_closedPoints_iff_injective_rationalPointMap`), then $f$ is
universally injective, surjective on all scheme points of $X$, bijective on
$\mathrm{closedPoints}(X)$, and bijective on $k$-rational points. -/
theorem ax_grothendieck_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    [LocallyOfFiniteType π] [CompactSpace X] {f : X ⟶ X} (hf : f ≫ π = π)
    (hinj : (closedPoints X).InjOn f) :
    UniversallyInjective f ∧ Function.Surjective f ∧
      Set.BijOn f (closedPoints X) (closedPoints X) ∧
      Function.Bijective (Scheme.Hom.RationalPoint.map hf (L := k)) := by
  have hinj_rat := (injOn_closedPoints_iff_injective_rationalPointMap π hf).mp hinj
  have hsurj := surjective_of_injective_rationalPointMap π hf hinj_rat
  let _ : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace π
  have : LocallyOfFiniteType (f ≫ π) := hf.symm ▸ inferInstance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f π
  have hsurj_cl : Set.SurjOn f (closedPoints X) (closedPoints X) := fun y hy ↦ by
    let pk : Spec (.of k) := IsLocalRing.closedPoint k
    have hid := specMap_algebraMap_self k
    obtain ⟨q, hq⟩ := surjective_rationalPointMap_of_injective_aux π hf hinj_rat
      (.mk (pointOfClosedPoint π y hy) ((pointOfClosedPoint_comp π y hy).trans hid.symm))
    refine ⟨q.hom pk, ?_, ?_⟩
    · simpa [pk, pointEquivClosedPoint_apply_coe] using
        ((pointEquivClosedPoint π) ⟨q.hom, q.comp_eq.trans hid⟩).2
    · have hpt := congrArg (fun z : π.RationalPoint k ↦ z.hom pk) hq
      simpa only [Scheme.Hom.RationalPoint.map_hom, Scheme.Hom.RationalPoint.mk_hom,
        Scheme.Hom.comp_apply, pointOfClosedPoint_apply π y hy pk] using hpt
  exact ⟨universallyInjective_of_injective_rationalPointMap π hf hinj_rat, hsurj,
    ⟨fun _ hx ↦ f.closedPoints_subset_preimage_closedPoints hx, hinj, hsurj_cl⟩,
    bijective_rationalPointMap_of_injective π hf hinj_rat⟩

end AlgebraicGeometry
