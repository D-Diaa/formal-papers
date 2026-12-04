module

public import PaperLib.FieldTheory.GaloisGroups.DisjointCritWreath.BranchLocus

/-!
# Exact Geometric Tower Degrees under Disjoint Projective Critical Orbits

Let $K$ be an algebraically closed field and $(p, q) \in K[X]^2$ a coprime rational map pair of
formal degree $d \ge 1$ with $W(p, q) \ne 0$ whose critical orbits on $\mathbb{P}^1(K)$ are
pairwise disjoint and injective:
$$\forall a, b \in \mathrm{Crit}_{\mathbb{P}^1}(p, q; K),\;\forall m, n \in \mathbb{N},\quad
  f^{\circ m}(a) = f^{\circ n}(b) \iff m = n \land a = b.$$
Combining recursive branch-locus control
(`Polynomial.branchPlaces_adjoin_rootSet_iteratedPreimagePoly_subset`), valuation-ring double-root
specialization (`Polynomial.mem_criticalPointsP1_of_two_roots_same_ord`), genus-zero Hurwitz
rigidity (`RatFunc.finrank_eq_one_of_forall_isUnramified`), and Galois diamond degree
multiplicativity, this module proves that the $d$ depth-$n$ subtree splitting fields over $E_1$ are
mutually linearly disjoint, yielding the exact geometric tower degree
$$[E_n : \mathrm{RatFunc}\,K] = [E_1 : \mathrm{RatFunc}\,K]^{\sum_{k < n} d^k}$$
for every $n \in \mathbb{N}$
(`Polynomial.finrank_adjoin_rootSet_iteratedPreimagePoly_of_disjoint_critOrbits`).

## Main declarations

* `IntermediateField.finrank_sup_eq_mul_of_inf_eq_bot`
* `Polynomial.nu_over_bu_props`
* `Polynomial.ord_finite_pos_of_restrict_eq`, `Polynomial.ord_infty_pos_of_restrict_eq`
* `Polynomial.finrank_adjoin_rootSet_iteratedPreimagePoly_of_disjoint_critOrbits`
-/

@[expose] public section

open Polynomial IntermediateField Module

namespace IntermediateField

/-- Galois diamond degree multiplicativity: in a finite Galois extension $E / F$, if $K_1, K_2$ are
intermediate fields with $K_1 / F$ normal and $K_1 \sqcap K_2 = \bot$, then
$[K_1 \sqcup K_2 : F] = [K_1 : F] \cdot [K_2 : F]$. -/
lemma finrank_sup_eq_mul_of_inf_eq_bot {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (K₁ K₂ : IntermediateField F E) [Normal F K₁]
    (hinf : K₁ ⊓ K₂ = ⊥) :
    finrank F ↥(K₁ ⊔ K₂) = finrank F K₁ * finrank F K₂ := by
  have _ : IsGalois K₂ E := IsGalois.tower_top_of_isGalois F K₂ E
  have _ : IsGalois F K₁ := ⟨⟩
  let φ := IntermediateField.restrictRestrictAlgEquivMapHom F K₁ K₂ E
  have hsurj : Function.Surjective φ :=
    IntermediateField.restrictRestrictAlgEquivMapHom_surjective K₁ K₂ hinf
  have hker_card : Nat.card φ.ker = finrank ↥(K₁ ⊔ K₂) E := by
    rw [← IsGalois.card_fixingSubgroup_eq_finrank (K₁ ⊔ K₂)]
    let f : φ.ker →* (K₁ ⊔ K₂).fixingSubgroup :=
      { toFun := fun ⟨σ, hσ⟩ ↦
          ⟨σ.restrictScalars F, by
            rw [fixingSubgroup_sup]
            refine ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ ?_,
              (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ σ.commutes ⟨x, hx⟩⟩
            have h1 := congrArg (fun g : K₁ ≃ₐ[F] K₁ ↦ (g ⟨x, hx⟩ : E))
              (MonoidHom.mem_ker.mp hσ)
            rw [IntermediateField.restrictRestrictAlgEquivMapHom_apply] at h1
            exact h1⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    refine Nat.card_congr (Equiv.ofBijective f ⟨fun ⟨σ, _⟩ ⟨τ, _⟩ h ↦ ?_, fun ⟨ρ, hρ⟩ ↦ ?_⟩)
    · apply Subtype.ext; apply AlgEquiv.restrictScalars_injective F
      exact congrArg Subtype.val h
    · rw [fixingSubgroup_sup] at hρ
      let σ : E ≃ₐ[K₂] E := K₂.fixingSubgroupEquiv ⟨ρ, hρ.2⟩
      have hσ_ker : σ ∈ φ.ker := by
        rw [MonoidHom.mem_ker]
        ext ⟨x, hx⟩
        rw [IntermediateField.restrictRestrictAlgEquivMapHom_apply]
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hρ.1 x hx
      refine ⟨⟨σ, hσ_ker⟩, Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)⟩
  have hidx := Subgroup.index_mul_card φ.ker
  have hidx_eq : φ.ker.index = finrank F K₁ := by
    rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
      IsGalois.card_aut_eq_finrank F K₁]
  rw [hidx_eq, hker_card, IsGalois.card_aut_eq_finrank K₂ E] at hidx
  have h1 := Module.finrank_mul_finrank F ↥(K₁ ⊔ K₂) E
  have h2 := Module.finrank_mul_finrank F K₂ E
  have hpos : 0 < finrank ↥(K₁ ⊔ K₂) E := Module.finrank_pos
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc finrank F ↥(K₁ ⊔ K₂) * finrank ↥(K₁ ⊔ K₂) E
      = finrank F E := h1
    _ = finrank F K₂ * finrank K₂ E := h2.symm
    _ = finrank F K₂ * (finrank F K₁ * finrank ↥(K₁ ⊔ K₂) E) := by rw [← hidx]
    _ = (finrank F K₁ * finrank F K₂) * finrank ↥(K₁ ⊔ K₂) E := by ring

end IntermediateField

namespace Polynomial

section GeometricTower

/-- Base-switched inductive properties over `Bu ≃ₐ[K] RatFunc K`. -/
lemma nu_over_bu_props.{u, v}
    {K : Type u} [Field K] [IsAlgClosed K]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0)
    (n : ℕ)
    (ih : ∀ {E' : Type v} [Field E'] [Algebra K E'] [Algebra (RatFunc K) E']
        [IsScalarTower K (RatFunc K) E'],
      ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).map
        (algebraMap (RatFunc K) E')).Splits →
      ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
        (algebraMap (RatFunc K) E')).Splits →
      finrank (RatFunc K) (IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).rootSet E')) =
      (finrank (RatFunc K) (IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E'))) ^
          (∑ k ∈ Finset.range n, d ^ k))
    {M : Type v} [Field M] [Algebra K M] [Algebra (RatFunc K) M] [IsScalarTower K (RatFunc K) M]
    {Bu : Type v} [Field Bu] [Algebra K Bu] [Algebra Bu M] [IsScalarTower K Bu M]
    [FiniteDimensional Bu M] (hBu_ff : TauCeti.IsFunctionField K Bu)
    (eBu : RatFunc K ≃ₐ[K] Bu)
    (hcomm : ∀ r : RatFunc K, algebraMap (RatFunc K) M r = algebraMap Bu M (eBu r))
    (Nu : IntermediateField Bu M) [FiniteDimensional Bu Nu]
    {u : M} (hu_eq : algebraMap (RatFunc K) M RatFunc.X = u) (hu_tr : Transcendental K u)
    (hsplit_u : (iteratedPreimagePoly d p q n u).Splits)
    (hNu_sub : Nu.toSubfield =
      Subfield.closure (Set.range (algebraMap Bu M) ∪ (iteratedPreimagePoly d p q n u).rootSet M))
    (qDeg : ℕ)
    (hqDeg : ∀ {E1 : Type v} [Field E1] [Algebra K E1] [Algebra (RatFunc K) E1]
        [IsScalarTower K (RatFunc K) E1],
      IsSplittingField (RatFunc K) E1 (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)) →
      finrank (RatFunc K) E1 = qDeg) :
    finrank Bu Nu = qDeg ^ (∑ k ∈ Finset.range n, d ^ k) ∧
    ∀ P1 : TauCeti.Place K Bu,
      P1 ∈ TauCeti.Place.branchPlaces (k := K) (F := Bu) K Nu →
      ∃ a ∈ criticalPointsP1 d p q K, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        P1 = (((evalP1 K d p q)^[m] a).ratFuncPlace).map eBu := by
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  let F1 : (RatFunc K)[X] := iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)
  let Fn : (RatFunc K)[X] := iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)
  have hpoly_eq_u : Fn.map (algebraMap (RatFunc K) M) = iteratedPreimagePoly d p q n u := by
    have := map_iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K) (L := RatFunc K) (M := M)
    rwa [hu_eq] at this
  have hsplit_M_n : (Fn.map (algebraMap (RatFunc K) M)).Splits := hpoly_eq_u ▸ hsplit_u
  let M_rf : IntermediateField (RatFunc K) M := IntermediateField.adjoin (RatFunc K) (Fn.rootSet M)
  have _ : IsSplittingField (RatFunc K) M_rf Fn :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit_M_n
  have _ : FiniteDimensional (RatFunc K) M_rf := IsSplittingField.finiteDimensional M_rf Fn
  let Ω := AlgebraicClosure M
  have hsplit_Ω_1 : (F1.map (algebraMap (RatFunc K) Ω)).Splits := IsAlgClosed.splits _
  have hsplit_Ω_n : (Fn.map (algebraMap (RatFunc K) Ω)).Splits := IsAlgClosed.splits _
  have hih_Ω := ih hsplit_Ω_1 hsplit_Ω_n
  let Ω_rf_n := IntermediateField.adjoin (RatFunc K) (Fn.rootSet Ω)
  let Ω_rf_1 := IntermediateField.adjoin (RatFunc K) (F1.rootSet Ω)
  have _ : IsSplittingField (RatFunc K) Ω_rf_n Fn :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit_Ω_n
  have hsf_Ω1 : IsSplittingField (RatFunc K) Ω_rf_1 F1 :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit_Ω_1
  have eq_n : finrank (RatFunc K) M_rf = finrank (RatFunc K) Ω_rf_n :=
    ((IsSplittingField.algEquiv M_rf Fn).trans
      (IsSplittingField.algEquiv Ω_rf_n Fn).symm).toLinearEquiv.finrank_eq
  have eq_1 : finrank (RatFunc K) Ω_rf_1 = qDeg := hqDeg hsf_Ω1
  have hroot_eq : Fn.rootSet M = (iteratedPreimagePoly d p q n u).rootSet M := by
    ext z
    rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h n ht),
      mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h n hu_tr),
      aeval_def, eval₂_eq_eval_map, hpoly_eq_u, aeval_def, eval₂_eq_eval_map,
      Algebra.algebraMap_self, Polynomial.map_id]
  have hrange : Set.range (algebraMap (RatFunc K) M) = Set.range (algebraMap Bu M) := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨eBu r, (hcomm r).symm⟩
    · rintro ⟨b, rfl⟩; exact ⟨eBu.symm b, by rw [hcomm, eBu.apply_symm_apply]⟩
  have hsub_eq : M_rf.toSubfield = Nu.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, hNu_sub, hrange, hroot_eq]
  have hcar (z : M) : z ∈ M_rf ↔ z ∈ Nu := SetLike.ext_iff.mp hsub_eq z
  let eM : M_rf ≃ₐ[K] Nu :=
    { toFun := fun x ↦ ⟨x.1, (hcar x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (hcar x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have he_comm : ∀ r : RatFunc K,
      eM (algebraMap (RatFunc K) M_rf r) = algebraMap Bu Nu (eBu r) := fun r ↦
    Subtype.ext (hcomm r)
  have hfinrank : finrank Bu Nu = qDeg ^ (∑ k ∈ Finset.range n, d ^ k) := by
    have hfin_eq : finrank (RatFunc K) M_rf = finrank Bu Nu :=
      Algebra.finrank_eq_of_equiv_equiv eBu.toRingEquiv eM.toRingEquiv
        (RingHom.ext fun r ↦ (he_comm r).symm)
    rw [← hfin_eq, eq_n, hih_Ω, eq_1]
  refine ⟨hfinrank, fun P1 hP1_br ↦ ?_⟩
  set Q1 : TauCeti.Place K (RatFunc K) := P1.map eBu.symm
  have hP1_eq : P1 = Q1.map eBu := (TauCeti.Place.map_map_symm eBu P1).symm
  have hQ1_br : Q1 ∈ TauCeti.Place.branchPlaces K M_rf := by
    rw [TauCeti.Place.mem_branchPlaces_iff]
    intro hunramQ1
    rw [TauCeti.Place.mem_branchPlaces_iff] at hP1_br
    apply hP1_br
    rw [hP1_eq]
    exact (isUnramified_map_iff_of_isAlgClosed (TauCeti.IsFunctionField.ratFunc K) hBu_ff eBu eM
      he_comm Q1).mpr hunramQ1
  obtain ⟨a, ha, m, hm1, hmn, hQ1_eq⟩ :=
    branchPlaces_adjoin_rootSet_iteratedPreimagePoly_subset hd h hW n hsplit_M_n hQ1_br
  exact ⟨a, ha, m, hm1, hmn, by rw [hP1_eq, hQ1_eq]⟩

/-- Transporting everywhere-unramified extensions along `eBu : RatFunc K ≃ₐ[K] Bu` forces
`[I : Bu] = 1`. -/
private lemma finrank_eq_one_of_forall_isUnramified_of_equiv_wrap
    {K Bu I : Type*} [Field K] [IsAlgClosed K] [Field Bu] [Field I]
    [Algebra K Bu] [Algebra K I] [Algebra Bu I] [IsScalarTower K Bu I]
    [FiniteDimensional Bu I] [Algebra.IsSeparable Bu I]
    (hBu_ff : TauCeti.IsFunctionField K Bu) (eBu : RatFunc K ≃ₐ[K] Bu)
    (hunram_Bu : ∀ P : TauCeti.Place K Bu, P.IsUnramified (k' := K) (F' := I)) :
    finrank Bu I = 1 := by
  let _ : Algebra (RatFunc K) I := ((algebraMap Bu I).comp eBu.toRingHom).toAlgebra
  have hcomm : ∀ r : RatFunc K, algebraMap (RatFunc K) I r = algebraMap Bu I (eBu r) := fun _ ↦ rfl
  have _ : IsScalarTower K (RatFunc K) I :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      change algebraMap K I c = algebraMap Bu I (eBu (algebraMap K (RatFunc K) c))
      rw [eBu.commutes c, ← IsScalarTower.algebraMap_apply K Bu I]
  have hfin_eq : finrank (RatFunc K) I = finrank Bu I :=
    Algebra.finrank_eq_of_equiv_equiv eBu.toRingEquiv (RingEquiv.refl I)
      (RingHom.ext fun r ↦ (hcomm r).symm)
  have _ : FiniteDimensional (RatFunc K) I :=
    Module.finite_of_finrank_pos (hfin_eq ▸ Module.finrank_pos (R := Bu) (M := I))
  have _ : Algebra.IsSeparable (RatFunc K) I :=
    Algebra.IsSeparable.of_equiv_equiv eBu.symm.toRingEquiv (RingEquiv.refl I)
      (RingHom.ext fun b ↦ by
        simp [RingHom.comp_apply, hcomm (eBu.symm b), eBu.apply_symm_apply])
  rw [← hfin_eq]
  refine RatFunc.finrank_eq_one_of_forall_isUnramified fun P ↦ ?_
  exact (isUnramified_map_iff_of_isAlgClosed (TauCeti.IsFunctionField.ratFunc K) hBu_ff eBu
    (AlgEquiv.refl : I ≃ₐ[K] I) hcomm P).mp (hunram_Bu (P.map eBu))

/-- Positivity of $Q$-adic order of $w - c$ when $Q$ restricts on `(RatFunc K)⟮w⟯` to the
transported finite place at $c \in K$. -/
lemma ord_finite_pos_of_restrict_eq
    {K M : Type*} [Field K] [Field M] [Algebra K M] [Algebra (RatFunc K) M]
    [IsScalarTower K (RatFunc K) M] [FiniteDimensional (RatFunc K) M]
    {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    {w : M} (hw : w ∈ (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet M)
    (Q : TauCeti.Place K M) (c : K)
    (hw_res :
      let _ : Algebra.IsIntegral ((RatFunc K)⟮w⟯ : IntermediateField (RatFunc K) M) M :=
        Algebra.IsIntegral.of_finite _ _
      Q.restrict K ((RatFunc K)⟮w⟯ : IntermediateField (RatFunc K) M) =
        ((P1.finite c).ratFuncPlace).map (algEquivAdjoinRootOne h hw)) :
    0 < Q.ord (w - algebraMap K M c) := by
  have _ : FiniteDimensional ((RatFunc K)⟮w⟯ : IntermediateField (RatFunc K) M) M :=
    Module.Finite.of_restrictScalars_finite (RatFunc K) _ M
  have _ : Algebra.IsIntegral ((RatFunc K)⟮w⟯ : IntermediateField (RatFunc K) M) M :=
    Algebra.IsIntegral.of_finite _ _
  set eBw := algEquivAdjoinRootOne h hw
  have heBw_X : algebraMap ((RatFunc K)⟮w⟯ : IntermediateField (RatFunc K) M) M
      (eBw RatFunc.X) = w := algEquivAdjoinRootOne_X h hw
  have hram_pos : (0 : ℤ) < TauCeti.Place.ramificationIdx
      ((RatFunc K)⟮w⟯ : IntermediateField (RatFunc K) M) Q :=
    Nat.cast_pos.mpr (TauCeti.Place.ramificationIdx_pos _ Q)
  have hw_sub : w - algebraMap K M c =
      algebraMap ((RatFunc K)⟮w⟯ : IntermediateField (RatFunc K) M) M
        (eBw (RatFunc.X - RatFunc.C c)) := by
    rw [map_sub, map_sub, heBw_X, ← RatFunc.algebraMap_eq_C, eBw.commutes,
      ← IsScalarTower.algebraMap_apply K _ M c]
  rw [hw_sub, TauCeti.Place.ord_algebraMap_restrict K _ Q, hw_res,
    TauCeti.Place.ord_map_apply, P1.ratFuncPlace_finite,
    TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self, mul_one]
  exact hram_pos

/-- Positivity of $Q$-adic order of $w^{-1}$ when $Q$ restricts on `(RatFunc K)⟮w⟯` to the
transported infinite place. -/
lemma ord_infty_pos_of_restrict_eq
    {K M : Type*} [Field K] [Field M] [Algebra K M] [Algebra (RatFunc K) M]
    [IsScalarTower K (RatFunc K) M] [FiniteDimensional (RatFunc K) M]
    {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    {w : M} (hw : w ∈ (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet M)
    (Q : TauCeti.Place K M)
    (hw_res :
      let _ : Algebra.IsIntegral ((RatFunc K)⟮w⟯ : IntermediateField (RatFunc K) M) M :=
        Algebra.IsIntegral.of_finite _ _
      Q.restrict K ((RatFunc K)⟮w⟯ : IntermediateField (RatFunc K) M) =
        ((P1.infty : P1 K).ratFuncPlace).map (algEquivAdjoinRootOne h hw)) :
    0 < Q.ord w⁻¹ := by
  have _ : FiniteDimensional ((RatFunc K)⟮w⟯ : IntermediateField (RatFunc K) M) M :=
    Module.Finite.of_restrictScalars_finite (RatFunc K) _ M
  have _ : Algebra.IsIntegral ((RatFunc K)⟮w⟯ : IntermediateField (RatFunc K) M) M :=
    Algebra.IsIntegral.of_finite _ _
  set eBw := algEquivAdjoinRootOne h hw
  have heBw_X : algebraMap ((RatFunc K)⟮w⟯ : IntermediateField (RatFunc K) M) M
      (eBw RatFunc.X) = w := algEquivAdjoinRootOne_X h hw
  have hram_pos : (0 : ℤ) < TauCeti.Place.ramificationIdx
      ((RatFunc K)⟮w⟯ : IntermediateField (RatFunc K) M) Q :=
    Nat.cast_pos.mpr (TauCeti.Place.ramificationIdx_pos _ Q)
  have hw_inv : w⁻¹ =
      algebraMap ((RatFunc K)⟮w⟯ : IntermediateField (RatFunc K) M) M
        (eBw (RatFunc.X : RatFunc K)⁻¹) := by
    rw [map_inv₀, map_inv₀, heBw_X]
  rw [hw_inv, TauCeti.Place.ord_algebraMap_restrict K _ Q, hw_res,
    TauCeti.Place.ord_map_apply, P1.ratFuncPlace_infty,
    TauCeti.Place.ord_infty_inv_X, mul_one]
  exact hram_pos

private lemma false_of_two_roots_restrict_iter
    {K M : Type*} [Field K] [Field M] [Algebra K M] [Algebra (RatFunc K) M]
    [IsScalarTower K (RatFunc K) M] [FiniteDimensional (RatFunc K) M]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q)
    (hdisj : ∀ a ∈ criticalPointsP1 d p q K, ∀ b ∈ criticalPointsP1 d p q K,
      ∀ m n : ℕ, (evalP1 K d p q)^[m] a = (evalP1 K d p q)^[n] b ↔ m = n ∧ a = b)
    {u v : M}
    (hu : u ∈ (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet M)
    (hv : v ∈ (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet M)
    (huv : u ≠ v) (Q : TauCeti.Place K M)
    {a b : P1 K} (ha : a ∈ criticalPointsP1 d p q K) (hb : b ∈ criticalPointsP1 d p q K)
    {m1 m2 : ℕ} (hm1 : 1 ≤ m1)
    (hQu :
      let _ : Algebra.IsIntegral ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M) M :=
        Algebra.IsIntegral.of_finite _ _
      Q.restrict K ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M) =
        (((evalP1 K d p q)^[m1] a).ratFuncPlace).map (algEquivAdjoinRootOne h hu))
    (hQv :
      let _ : Algebra.IsIntegral ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M) M :=
        Algebra.IsIntegral.of_finite _ _
      Q.restrict K ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M) =
        (((evalP1 K d p q)^[m2] b).ratFuncPlace).map (algEquivAdjoinRootOne h hv)) :
    False := by
  have _ : Algebra.IsIntegral (RatFunc K) M := Algebra.IsIntegral.of_finite _ _
  have _ : FiniteDimensional (RatFunc K) ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M) :=
    IntermediateField.adjoin.finiteDimensional
      (IsAlgebraic.isIntegral ⟨iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K),
        iteratedPreimagePoly_ne_zero h 1 RatFunc.transcendental_X,
        aeval_eq_zero_of_mem_rootSet hu⟩)
  have _ : FiniteDimensional (RatFunc K) ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M) :=
    IntermediateField.adjoin.finiteDimensional
      (IsAlgebraic.isIntegral ⟨iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K),
        iteratedPreimagePoly_ne_zero h 1 RatFunc.transcendental_X,
        aeval_eq_zero_of_mem_rootSet hv⟩)
  have _ : FiniteDimensional ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M) M :=
    Module.Finite.of_restrictScalars_finite (RatFunc K) _ M
  have _ : FiniteDimensional ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M) M :=
    Module.Finite.of_restrictScalars_finite (RatFunc K) _ M
  have _ : Algebra.IsIntegral (RatFunc K) ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M) :=
    Algebra.IsIntegral.of_finite _ _
  have _ : Algebra.IsIntegral (RatFunc K) ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M) :=
    Algebra.IsIntegral.of_finite _ _
  have _ : Algebra.IsIntegral ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M) M :=
    Algebra.IsIntegral.of_finite _ _
  have _ : Algebra.IsIntegral ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M) M :=
    Algebra.IsIntegral.of_finite _ _
  have _ : IsScalarTower K (RatFunc K) ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K _ M c)
  have _ : IsScalarTower K (RatFunc K) ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K _ M c)
  have _ : IsScalarTower K ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M) M :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M) M :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hP0_a : Q.restrict K (RatFunc K) = ((evalP1 K d p q)^[m1 + 1] a).ratFuncPlace := by
    have hrr : (Q.restrict K ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M)).restrict K
        (RatFunc K) = Q.restrict K (RatFunc K) := TauCeti.Place.restrict_restrict Q
    rw [← hrr, hQu, Function.iterate_succ_apply']
    exact restrict_map_ratFuncPlace_eq_evalP1 hd h hu ((evalP1 K d p q)^[m1] a)
  have hP0_b : Q.restrict K (RatFunc K) = ((evalP1 K d p q)^[m2 + 1] b).ratFuncPlace := by
    have hrr : (Q.restrict K ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M)).restrict K
        (RatFunc K) = Q.restrict K (RatFunc K) := TauCeti.Place.restrict_restrict Q
    rw [← hrr, hQv, Function.iterate_succ_apply']
    exact restrict_map_ratFuncPlace_eq_evalP1 hd h hv ((evalP1 K d p q)^[m2] b)
  obtain ⟨hm12, hab⟩ := (hdisj a ha b hb (m1 + 1) (m2 + 1)).mp
    (P1.ratFuncPlace_injective K (hP0_a.symm.trans hP0_b))
  have hδ_eq : (evalP1 K d p q)^[m2] b = (evalP1 K d p q)^[m1] a := by
    have hm_eq : m1 = m2 := Nat.succ.inj hm12
    subst hm_eq hab; rfl
  rw [hδ_eq] at hQv
  have hhtM : Transcendental K (algebraMap (RatFunc K) M RatFunc.X) :=
    RatFunc.transcendental_X.algHom (Algebra.algHom K (RatFunc K) M)
      (algebraMap (RatFunc K) M).injective
  have huM : u ∈
      (iteratedPreimagePoly d p q 1 (algebraMap (RatFunc K) M RatFunc.X)).rootSet M := by
    rw [← map_iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K), rootSet_map]; exact hu
  have hvM : v ∈
      (iteratedPreimagePoly d p q 1 (algebraMap (RatFunc K) M RatFunc.X)).rootSet M := by
    rw [← map_iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K), rootSet_map]; exact hv
  have hγ_crit : (evalP1 K d p q)^[m1] a ∈ criticalPointsP1 d p q K := by
    cases hγ : (evalP1 K d p q)^[m1] a with
    | finite c =>
      exact mem_criticalPointsP1_of_two_roots_same_ord hd h hhtM huv huM hvM Q (.finite c)
        (ord_finite_pos_of_restrict_eq h hu Q c (hγ ▸ hQu))
        (ord_finite_pos_of_restrict_eq h hv Q c (hγ ▸ hQv))
    | infty =>
      exact mem_criticalPointsP1_of_two_roots_same_ord hd h hhtM huv huM hvM Q .infty
        (ord_infty_pos_of_restrict_eq h hu Q (hγ ▸ hQu))
        (ord_infty_pos_of_restrict_eq h hv Q (hγ ▸ hQv))
  have hm1_zero : m1 = 0 := ((hdisj a ha ((evalP1 K d p q)^[m1] a) hγ_crit m1 0).mp rfl).1
  omega

/-- Linear disjointness (`Nu_Bu u ⊓ HS_Bu = ⊥`) for the `Finset.cons` step in the geometric
tower degree proof, isolated with opaque `M`, `E1`, `Nu`, and `S` parameters. -/
private lemma finrank_adjoin_rootSet_succ_inf_bot.{u, v}
    {K : Type u} [Field K] [IsAlgClosed K]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0)
    (hdisj : ∀ a ∈ criticalPointsP1 d p q K, ∀ b ∈ criticalPointsP1 d p q K,
      ∀ m n : ℕ, (evalP1 K d p q)^[m] a = (evalP1 K d p q)^[n] b ↔ m = n ∧ a = b)
    (n : ℕ)
    {M : Type v} [Field M] [Algebra K M] [Algebra (RatFunc K) M] [IsScalarTower K (RatFunc K) M]
    [FiniteDimensional (RatFunc K) M] [Normal (RatFunc K) M] [Algebra.IsSeparable (RatFunc K) M]
    (hsplit_M_1 : ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) M)).Splits)
    (E1 : IntermediateField (RatFunc K) M)
    (hE1_eq : E1 = IntermediateField.adjoin (RatFunc K)
      ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet M))
    (Nu : (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet M →
      IntermediateField (RatFunc K) M)
    (hu_Bu : ∀ w : (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet M,
      (RatFunc K)⟮(w : M)⟯ ≤ Nu w)
    (hu_E1 : ∀ w : (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet M,
      (RatFunc K)⟮(w : M)⟯ ≤ E1)
    (hbr_all : ∀ w : (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet M,
      let Bu_w : IntermediateField (RatFunc K) M := (RatFunc K)⟮(w : M)⟯
      let Nu_Bu_w : IntermediateField Bu_w M := IntermediateField.extendScalars (hu_Bu w)
      let _ : FiniteDimensional Bu_w M :=
        Module.Finite.of_restrictScalars_finite (RatFunc K) Bu_w M
      let _ : FiniteDimensional Bu_w Nu_Bu_w := inferInstance
      ∀ P1 : TauCeti.Place K Bu_w,
        P1 ∈ TauCeti.Place.branchPlaces (k := K) (F := Bu_w) K Nu_Bu_w →
        ∃ a ∈ criticalPointsP1 d p q K, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
          P1 = (((evalP1 K d p q)^[m] a).ratFuncPlace).map (algEquivAdjoinRootOne h w.2))
    (u : (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet M)
    (S : Finset ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet M))
    (huS : u ∉ S) :
    let Bu_u : IntermediateField (RatFunc K) M := (RatFunc K)⟮(u : M)⟯
    let Nu_Bu_u : IntermediateField Bu_u M := IntermediateField.extendScalars (hu_Bu u)
    let HS_Bu : IntermediateField Bu_u M :=
      IntermediateField.extendScalars (le_sup_right.trans' (hu_E1 u) : Bu_u ≤ S.sup Nu ⊔ E1)
    Nu_Bu_u ⊓ HS_Bu = ⊥ := by
  intro Bu_u Nu_Bu_u HS_Bu
  set I : IntermediateField Bu_u M := Nu_Bu_u ⊓ HS_Bu
  have _ : FiniteDimensional (RatFunc K) Bu_u := inferInstance
  have _ : FiniteDimensional Bu_u M :=
    Module.Finite.of_restrictScalars_finite (RatFunc K) Bu_u M
  have _ : FiniteDimensional Bu_u Nu_Bu_u := inferInstance
  have _ : FiniteDimensional Bu_u HS_Bu := inferInstance
  have _ : FiniteDimensional Bu_u I := inferInstance
  have _ : IsGalois (RatFunc K) M := ⟨⟩
  have _ : IsGalois Bu_u M := IsGalois.tower_top_of_isGalois (RatFunc K) Bu_u M
  have _ : Algebra.IsSeparable Bu_u M := inferInstance
  have _ : Algebra.IsSeparable Bu_u I := Algebra.isSeparable_tower_bot_of_isSeparable Bu_u I M
  have _ : Algebra.IsIntegral (RatFunc K) Bu_u := Algebra.IsIntegral.of_finite _ _
  have _ : Algebra.IsIntegral Bu_u Nu_Bu_u := Algebra.IsIntegral.of_finite _ _
  have _ : Algebra.IsIntegral Bu_u I := Algebra.IsIntegral.of_finite _ _
  have _ : IsScalarTower K (RatFunc K) Bu_u :=
    IsScalarTower.of_algebraMap_eq fun c ↦
      Subtype.ext (IsScalarTower.algebraMap_apply K (RatFunc K) M c)
  have _ : IsScalarTower K Bu_u M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K Bu_u I := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K Bu_u Nu_Bu_u := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hBu_ff : TauCeti.IsFunctionField K Bu_u :=
    (TauCeti.IsFunctionField.ratFunc K).finite_extension
  let eBu : RatFunc K ≃ₐ[K] Bu_u := algEquivAdjoinRootOne h u.2
  have hunram_Bu (Pu : TauCeti.Place K Bu_u) : Pu.IsUnramified (k' := K) (F' := I) := by
    by_contra hnot_unram
    rw [TauCeti.Place.isUnramified_iff_forall_le_inertiaField hBu_ff] at hnot_unram
    push Not at hnot_unram
    obtain ⟨Q, hQ_res, hI_not_le⟩ := hnot_unram
    have hPu_br_Nu : Pu ∈ TauCeti.Place.branchPlaces (k := K) (F := Bu_u) K Nu_Bu_u := by
      rw [TauCeti.Place.mem_branchPlaces_iff,
        TauCeti.Place.isUnramified_iff_forall_le_inertiaField hBu_ff]
      intro hall
      exact hI_not_le (inf_le_left.trans (hall Q hQ_res))
    obtain ⟨a, ha, m1, hm1_pos, _, hPu_eq⟩ := hbr_all u Pu hPu_br_Nu
    set γ := (evalP1 K d p q)^[m1] a
    set P0 : TauCeti.Place K (RatFunc K) := Q.restrict K (RatFunc K)
    have hP0_eq : P0 = (evalP1 K d p q γ).ratFuncPlace := by
      have hrr : (Q.restrict K Bu_u).restrict K (RatFunc K) = P0 :=
        TauCeti.Place.restrict_restrict Q
      rw [← hrr, hQ_res, hPu_eq]
      exact restrict_map_ratFuncPlace_eq_evalP1 hd h u.2 γ
    have hP0_iter : P0 = ((evalP1 K d p q)^[m1 + 1] a).ratFuncPlace := by
      rw [hP0_eq, Function.iterate_succ_apply']
    have hP0_unram_E1 : P0.IsUnramified (k' := K) (F' := E1) := by
      by_contra hP0_br_E1
      have hP0_br_adj : P0 ∈ TauCeti.Place.branchPlaces K
          (IntermediateField.adjoin (RatFunc K)
            ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet M)) := by
        rw [TauCeti.Place.mem_branchPlaces_iff,
          ← TauCeti.Place.isUnramified_iff_of_algEquiv P0 (IntermediateField.equivOfEq hE1_eq)]
        exact hP0_br_E1
      obtain ⟨b, hb, hP0_b⟩ :=
        branchPlaces_adjoin_rootSet_iteratedPreimagePoly_one_subset hd h hW hsplit_M_1 hP0_br_adj
      have heq_p1 : (evalP1 K d p q)^[m1 + 1] a = (evalP1 K d p q)^[1] b :=
        P1.ratFuncPlace_injective K (hP0_iter.symm.trans hP0_b.symm)
      obtain ⟨hm_eq, _⟩ := (hdisj a ha b hb (m1 + 1) 1).mp heq_p1
      omega
    set T0 : IntermediateField (RatFunc K) M := TauCeti.Place.inertiaField (RatFunc K) Q
    have hE1_le_T0 : E1 ≤ T0 :=
      ((TauCeti.Place.isUnramified_iff_forall_le_inertiaField
        (TauCeti.IsFunctionField.ratFunc K) P0 E1).mp hP0_unram_E1) Q rfl
    have hinertia_eq (B : IntermediateField (RatFunc K) M) (hB_T0 : B ≤ T0) :
        (TauCeti.Place.inertiaField B Q : Set M) = (T0 : Set M) := by
      ext x
      rw [SetLike.mem_coe, SetLike.mem_coe, TauCeti.Place.mem_inertiaField_iff,
        TauCeti.Place.mem_inertiaField_iff]
      have hmap := Q.integers.map_restrictScalarsHom_inertiaSubgroup B
      constructor
      · intro hx g hg
        have hgB : (g : M ≃ₐ[RatFunc K] M) ∈ B.fixingSubgroup :=
          (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun b hb ↦
            (TauCeti.Place.mem_inertiaField_iff (RatFunc K) Q b).mp (hB_T0 hb) g hg
        have hmem : (g : M ≃ₐ[RatFunc K] M) ∈
            B.fixingSubgroup ⊓ (Q.integers.inertiaSubgroup (RatFunc K)).map
              (Q.integers.decompositionSubgroup (RatFunc K)).subtype :=
          ⟨hgB, g, hg, rfl⟩
        rw [← hmap] at hmem
        obtain ⟨τ, ⟨g', hg', rfl⟩, hτ_eq⟩ := hmem
        have hx' := hx g' hg'
        have happ := congrFun (congrArg DFunLike.coe hτ_eq) x
        exact happ.symm.trans hx'
      · intro hx g' hg'
        have hmem : AlgEquiv.restrictScalarsHom (RatFunc K) (g' : M ≃ₐ[B] M) ∈
            B.fixingSubgroup ⊓ (Q.integers.inertiaSubgroup (RatFunc K)).map
              (Q.integers.decompositionSubgroup (RatFunc K)).subtype := by
          rw [← hmap]; exact ⟨g', ⟨g', hg', rfl⟩, rfl⟩
        obtain ⟨g, hg, hg_eq⟩ := hmem.2
        have happ := congrFun (congrArg DFunLike.coe hg_eq) x
        exact happ.symm.trans (hx g hg)
    have hnot_HS_T0 : ¬ (S.sup Nu ⊔ E1 ≤ T0) := by
      intro hHS_T0
      apply hI_not_le
      intro x hxI
      rw [← SetLike.mem_coe, hinertia_eq Bu_u ((hu_E1 u).trans hE1_le_T0)]
      exact hHS_T0 hxI.2
    have hex_v : ∃ v ∈ S, ¬ (Nu v ≤ T0) := by
      by_contra hall_v
      push Not at hall_v
      exact hnot_HS_T0 (sup_le (Finset.sup_le hall_v) hE1_le_T0)
    obtain ⟨v, hvS, hnot_Nv_T0⟩ := hex_v
    have huv_ne : (u : M) ≠ (v : M) := fun heq ↦ huS (Subtype.ext heq ▸ hvS)
    let Bu_v : IntermediateField (RatFunc K) M := (RatFunc K)⟮(v : M)⟯
    let Nu_Bu_v : IntermediateField Bu_v M := IntermediateField.extendScalars (hu_Bu v)
    have _ : FiniteDimensional (RatFunc K) Bu_v := inferInstance
    have _ : FiniteDimensional Bu_v M :=
      Module.Finite.of_restrictScalars_finite (RatFunc K) Bu_v M
    have _ : FiniteDimensional Bu_v Nu_Bu_v := inferInstance
    have _ : Algebra.IsIntegral (RatFunc K) Bu_v := Algebra.IsIntegral.of_finite _ _
    have _ : Algebra.IsIntegral Bu_v Nu_Bu_v := Algebra.IsIntegral.of_finite _ _
    have _ : IsScalarTower K (RatFunc K) Bu_v :=
      IsScalarTower.of_algebraMap_eq fun c ↦
        Subtype.ext (IsScalarTower.algebraMap_apply K (RatFunc K) M c)
    have _ : IsScalarTower K Bu_v M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower K Bu_v Nu_Bu_v := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hBv_fd : TauCeti.IsFunctionField K Bu_v :=
      (TauCeti.IsFunctionField.ratFunc K).finite_extension
    set Pv : TauCeti.Place K Bu_v := Q.restrict K Bu_v
    have hPv_br : Pv ∈ TauCeti.Place.branchPlaces (k := K) (F := Bu_v) K Nu_Bu_v := by
      rw [TauCeti.Place.mem_branchPlaces_iff,
        TauCeti.Place.isUnramified_iff_forall_le_inertiaField hBv_fd]
      intro hall_v
      apply hnot_Nv_T0
      intro x hxNv
      have hx_in := hall_v Q rfl hxNv
      rwa [← SetLike.mem_coe, hinertia_eq Bu_v ((hu_E1 v).trans hE1_le_T0)] at hx_in
    obtain ⟨b, hb, m2, _, _, hPv_eq⟩ := hbr_all v Pv hPv_br
    exact false_of_two_roots_restrict_iter hd h hdisj u.2 v.2 huv_ne Q ha hb hm1_pos
      (hQ_res.trans hPu_eq) hPv_eq
  have hfin1 : finrank Bu_u I = 1 :=
    finrank_eq_one_of_forall_isUnramified_of_equiv_wrap hBu_ff eBu hunram_Bu
  exact IntermediateField.finrank_eq_one_iff.mp hfin1

/-- Inductive `succ` step for `finrank_adjoin_rootSet_iteratedPreimagePoly_of_disjoint_critOrbits`,
with opaque `M` satisfying `[FiniteDimensional]`, `[Normal]`, `[IsSeparable]`, and generating root
set equal to `⊤`. -/
private lemma finrank_adjoin_rootSet_succ_aux.{u, v}
    {K : Type u} [Field K] [IsAlgClosed K]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0)
    (hdisj : ∀ a ∈ criticalPointsP1 d p q K, ∀ b ∈ criticalPointsP1 d p q K,
      ∀ m n : ℕ, (evalP1 K d p q)^[m] a = (evalP1 K d p q)^[n] b ↔ m = n ∧ a = b)
    (n : ℕ)
    (ih : ∀ {E' : Type v} [Field E'] [Algebra K E'] [Algebra (RatFunc K) E']
        [IsScalarTower K (RatFunc K) E'],
      ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).map
        (algebraMap (RatFunc K) E')).Splits →
      ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
        (algebraMap (RatFunc K) E')).Splits →
      finrank (RatFunc K) (IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).rootSet E')) =
      (finrank (RatFunc K) (IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E'))) ^
          (∑ k ∈ Finset.range n, d ^ k))
    {M : Type v} [Field M] [Algebra K M] [Algebra (RatFunc K) M] [IsScalarTower K (RatFunc K) M]
    [FiniteDimensional (RatFunc K) M] [Normal (RatFunc K) M] [Algebra.IsSeparable (RatFunc K) M]
    (hsplit_M_n1 : ((iteratedPreimagePoly d p q (n + 1) (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) M)).Splits)
    (hM_top : IntermediateField.adjoin (RatFunc K)
      ((iteratedPreimagePoly d p q (n + 1) (RatFunc.X : RatFunc K)).rootSet M) = ⊤) :
    finrank (RatFunc K) M =
      (finrank (RatFunc K) (IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet M))) ^
          (∑ k ∈ Finset.range (n + 1), d ^ k) := by
  have hd_pos : 0 < d := by omega
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  have _ : IsGalois (RatFunc K) M := ⟨⟩
  set Fn1 := iteratedPreimagePoly d p q (n + 1) (RatFunc.X : RatFunc K)
  set F1 := iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)
  have hsplit_M_1 : (F1.map (algebraMap (RatFunc K) M)).Splits :=
    splits_iteratedPreimagePoly_one_of_splits hd_pos h n ht hsplit_M_n1
  set E1 : IntermediateField (RatFunc K) M := IntermediateField.adjoin (RatFunc K) (F1.rootSet M)
  have hsf_E1 : IsSplittingField (RatFunc K) E1 F1 :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit_M_1
  set qDeg := finrank (RatFunc K) E1
  have hqDeg_univ : ∀ {E' : Type v} [Field E'] [Algebra K E'] [Algebra (RatFunc K) E']
      [IsScalarTower K (RatFunc K) E'],
      IsSplittingField (RatFunc K) E' F1 → finrank (RatFunc K) E' = qDeg := by
    intro E' _ _ _ _ hsf'
    exact ((IsSplittingField.algEquiv E' F1).trans
      (IsSplittingField.algEquiv E1 F1).symm).toLinearEquiv.finrank_eq
  set R1 := F1.rootSet M
  have _ : Fintype R1 := F1.rootSetFintype M
  have hcard_R1 : Fintype.card R1 = d := by
    rw [← Nat.card_eq_fintype_card]
    simpa using card_rootSet_iteratedPreimagePoly_of_wronskian_ne_zero hd h hW 1 ht hsplit_M_1
  let Nu : R1 → IntermediateField (RatFunc K) M := fun u ↦
    IntermediateField.adjoin (RatFunc K)
      (insert (u : M) ((iteratedPreimagePoly d p q n (u : M)).rootSet M))
  let supField : Finset R1 → IntermediateField (RatFunc K) M := fun S ↦ S.sup Nu ⊔ E1
  have htop : supField Finset.univ = ⊤ := by
    rw [eq_top_iff, ← hM_top, IntermediateField.adjoin_le_iff]
    intro z hz
    obtain ⟨u, hu, hzu⟩ := (mem_rootSet_iteratedPreimagePoly_succ_iff h n ht z).mp hz
    let u1 : R1 := ⟨u, hu⟩
    have h1 : z ∈ Nu u1 := IntermediateField.subset_adjoin (RatFunc K) _ (Or.inr hzu)
    have h2a : Nu u1 ≤ Finset.univ.sup Nu := Finset.le_sup (Finset.mem_univ u1)
    have h2b : Finset.univ.sup Nu ≤ supField Finset.univ := le_sup_left
    exact h2b (h2a h1)
  let Bu : R1 → IntermediateField (RatFunc K) M := fun u ↦ (RatFunc K)⟮(u : M)⟯
  have hu_Bu (u : R1) : Bu u ≤ Nu u :=
    IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.subset_adjoin (RatFunc K) _ (Or.inl rfl))
  have hu_E1 (u : R1) : Bu u ≤ E1 :=
    IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin (RatFunc K) _ u.2)
  let Nu_Bu (u : R1) : IntermediateField (Bu u) M :=
    IntermediateField.extendScalars (hu_Bu u)
  have hNu_props (u : R1) :
      Normal (Bu u) (Nu_Bu u) ∧
      finrank (Bu u) (Nu_Bu u) = qDeg ^ (∑ k ∈ Finset.range n, d ^ k) ∧
      ∀ P1 : TauCeti.Place K (Bu u),
        let _ : FiniteDimensional (Bu u) M :=
          Module.Finite.of_restrictScalars_finite (RatFunc K) (Bu u) M
        let _ : FiniteDimensional (Bu u) (Nu_Bu u) := inferInstance
        P1 ∈ TauCeti.Place.branchPlaces (k := K) (F := Bu u) K (Nu_Bu u) →
        ∃ a ∈ criticalPointsP1 d p q K, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
          P1 = (((evalP1 K d p q)^[m] a).ratFuncPlace).map (algEquivAdjoinRootOne h u.2) := by
    have _ : FiniteDimensional (RatFunc K) (Bu u) := inferInstance
    have _ : FiniteDimensional (Bu u) M :=
      Module.Finite.of_restrictScalars_finite (RatFunc K) (Bu u) M
    have _ : FiniteDimensional (Bu u) (Nu_Bu u) := inferInstance
    have _ : Algebra.IsIntegral (RatFunc K) (Bu u) := Algebra.IsIntegral.of_finite _ _
    have _ : Algebra.IsIntegral (Bu u) (Nu_Bu u) := Algebra.IsIntegral.of_finite _ _
    have _ : IsScalarTower K (RatFunc K) (Bu u) :=
      IsScalarTower.of_algebraMap_eq fun c ↦
        Subtype.ext (IsScalarTower.algebraMap_apply K (RatFunc K) M c)
    have _ : IsScalarTower K (Bu u) M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower K (Bu u) (Nu_Bu u) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hu_tr : Transcendental K (u : M) :=
      transcendental_of_mem_rootSet_iteratedPreimagePoly h 1 ht u.2
    have hsplit_u : (iteratedPreimagePoly d p q n (u : M)).Splits :=
      hsplit_M_n1.of_dvd (Polynomial.map_ne_zero (iteratedPreimagePoly_ne_zero h (n + 1) ht))
        (iteratedPreimagePoly_dvd_succ_of_mem_rootSet_one hd h hW n u.2)
    let Fn_Bu : (Bu u)[X] := iteratedPreimagePoly d p q n
      (⟨(u : M), mem_adjoin_simple_self (RatFunc K) (u : M)⟩ : Bu u)
    have hFn_Bu_map : Fn_Bu.map (algebraMap (Bu u) M) = iteratedPreimagePoly d p q n (u : M) :=
      map_iteratedPreimagePoly d p q n
        (⟨(u : M), mem_adjoin_simple_self (RatFunc K) (u : M)⟩ : Bu u)
    have hsplit_Bu : (Fn_Bu.map (algebraMap (Bu u) M)).Splits := by
      rw [hFn_Bu_map]; exact hsplit_u
    have hNu_sub : (Nu_Bu u).toSubfield = Subfield.closure
        (Set.range (algebraMap (Bu u) M) ∪ (iteratedPreimagePoly d p q n (u : M)).rootSet M) := by
      have hcar : (Nu_Bu u : IntermediateField (Bu u) M).toSubfield = (Nu u).toSubfield := rfl
      rw [hcar, IntermediateField.adjoin_toSubfield]
      refine le_antisymm (Subfield.closure_le.mpr (Set.union_subset ?_ ?_))
        (Subfield.closure_le.mpr (Set.union_subset ?_ ?_))
      · rintro _ ⟨r, rfl⟩
        exact Subfield.subset_closure (Or.inl ⟨algebraMap (RatFunc K) (Bu u) r, rfl⟩)
      · rintro w (rfl | hw)
        · exact Subfield.subset_closure
            (Or.inl ⟨⟨(u : M), mem_adjoin_simple_self (RatFunc K) (u : M)⟩, rfl⟩)
        · exact Subfield.subset_closure (Or.inr hw)
      · rintro _ ⟨⟨b, hb⟩, rfl⟩
        have hle : (Bu u).toSubfield ≤ (Nu u).toSubfield := by
          rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield]
          exact Subfield.closure_mono (Set.union_subset Set.subset_union_left
            (Set.singleton_subset_iff.mpr (Or.inr (Or.inl rfl))))
        exact hle hb
      · intro w hw
        exact Subfield.subset_closure (Or.inr (Or.inr hw))
    have hnorm : Normal (Bu u) (Nu_Bu u) := by
      have heq_NuBu : Nu_Bu u = IntermediateField.adjoin (Bu u) (Fn_Bu.rootSet M) := by
        apply IntermediateField.toSubfield_injective
        have hroot_Bu : Fn_Bu.rootSet M = (iteratedPreimagePoly d p q n (u : M)).rootSet M := by
          rw [← hFn_Bu_map, rootSet_map]
        rw [hNu_sub, IntermediateField.adjoin_toSubfield, hroot_Bu]
      rw [heq_NuBu]
      have _ := IntermediateField.adjoin_rootSet_isSplittingField hsplit_Bu
      exact Normal.of_isSplittingField Fn_Bu
    have hBu_ff : TauCeti.IsFunctionField K (Bu u) :=
      (TauCeti.IsFunctionField.ratFunc K).finite_extension
    let eBu : RatFunc K ≃ₐ[K] Bu u := algEquivAdjoinRootOne h u.2
    have heBu_X : (eBu RatFunc.X : M) = (u : M) := algEquivAdjoinRootOne_X h u.2
    obtain ⟨hfinrank, hbr⟩ :
        finrank (Bu u) (Nu_Bu u) = qDeg ^ (∑ k ∈ Finset.range n, d ^ k) ∧
        ∀ P1 : TauCeti.Place K (Bu u),
          P1 ∈ TauCeti.Place.branchPlaces (k := K) (F := Bu u) K (Nu_Bu u) →
          ∃ a ∈ criticalPointsP1 d p q K, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
            P1 = (((evalP1 K d p q)^[m] a).ratFuncPlace).map eBu := by
      let algM_u : Algebra (RatFunc K) M := ((Bu u).val.toRingHom.comp eBu.toRingHom).toAlgebra
      have hstM_u : @IsScalarTower K (RatFunc K) M _ algM_u.toSMul _ :=
        @IsScalarTower.of_algebraMap_eq K (RatFunc K) M _ _ _ _ algM_u _ fun c ↦ by
          change algebraMap K M c = ((eBu (algebraMap K (RatFunc K) c) : Bu u) : M)
          rw [eBu.commutes c]; rfl
      exact @nu_over_bu_props K _ _ d hd p q h hW n ih M _ _ algM_u hstM_u (Bu u)
        _ _ _ _ _ hBu_ff eBu (fun _ ↦ rfl) (Nu_Bu u) _ (u : M) heBu_X hu_tr hsplit_u
        hNu_sub qDeg hqDeg_univ
    exact ⟨hnorm, hfinrank, fun P1 hP1 ↦ hbr P1 hP1⟩
  have hsup_finrank (S : Finset R1) :
      finrank (RatFunc K) (supField S) =
        qDeg * (qDeg ^ (∑ k ∈ Finset.range n, d ^ k)) ^ S.card := by
    induction S using Finset.cons_induction with
    | empty =>
      have heq : supField ∅ = E1 := by simp [supField]
      rw [heq, Finset.card_empty, pow_zero, mul_one]
    | cons u S huS ihS =>
      have heq_cons : supField (Finset.cons u S huS) = Nu u ⊔ supField S := by
        simp [supField, sup_assoc]
      have hBu_le_HS : Bu u ≤ supField S := le_sup_right.trans' (hu_E1 u)
      let HS_Bu : IntermediateField (Bu u) M := IntermediateField.extendScalars hBu_le_HS
      obtain ⟨hnorm_u, hdeg_u, _⟩ := hNu_props u
      have _ : FiniteDimensional (Bu u) M :=
        Module.Finite.of_restrictScalars_finite (RatFunc K) (Bu u) M
      have _ : IsGalois (Bu u) M := IsGalois.tower_top_of_isGalois (RatFunc K) (Bu u) M
      have hinf_bot : Nu_Bu u ⊓ HS_Bu = ⊥ :=
        finrank_adjoin_rootSet_succ_inf_bot hd h hW hdisj n hsplit_M_1 E1 rfl Nu hu_Bu hu_E1
          (fun w P1 hP1 ↦ (hNu_props w).2.2 P1 hP1) u S huS
      have hsup_Bu := finrank_sup_eq_mul_of_inf_eq_bot (Nu_Bu u) HS_Bu hinf_bot
      have hBu_le_cons : Bu u ≤ supField (Finset.cons u S huS) :=
        hBu_le_HS.trans (by rw [heq_cons]; exact le_sup_right)
      let Scons_Bu : IntermediateField (Bu u) M := IntermediateField.extendScalars hBu_le_cons
      have hcar_sup : ((Nu_Bu u ⊔ HS_Bu : IntermediateField (Bu u) M) : Set M) =
          (Scons_Bu : Set M) := by
        change ((Nu_Bu u ⊔ HS_Bu : IntermediateField (Bu u) M).restrictScalars (RatFunc K) :
          Set M) = (supField (Finset.cons u S huS) : Set M)
        rw [heq_cons]
        congr 1
        apply IntermediateField.toSubfield_injective
        rw [IntermediateField.restrictScalars_toSubfield, IntermediateField.sup_toSubfield,
          IntermediateField.sup_toSubfield]
        rfl
      have hfin_eq : finrank (Bu u) Scons_Bu = finrank (Bu u) ↥(Nu_Bu u ⊔ HS_Bu) :=
        (IntermediateField.equivOfEq (IntermediateField.toSubfield_injective
          (SetLike.ext'_iff.mpr hcar_sup.symm))).toLinearEquiv.finrank_eq
      have hmul_cons : finrank (RatFunc K) (Bu u) * finrank (Bu u) Scons_Bu =
          finrank (RatFunc K) (supField (Finset.cons u S huS)) := by
        let e : Scons_Bu ≃ₐ[RatFunc K] supField (Finset.cons u S huS) :=
          { toFun := fun x ↦ ⟨x.1, x.2⟩
            invFun := fun x ↦ ⟨x.1, x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            commutes' := fun _ ↦ rfl }
        rw [← e.toLinearEquiv.finrank_eq]
        exact Module.finrank_mul_finrank (RatFunc K) (Bu u) Scons_Bu
      have hmul_S : finrank (RatFunc K) (Bu u) * finrank (Bu u) HS_Bu =
          finrank (RatFunc K) (supField S) := by
        let e : HS_Bu ≃ₐ[RatFunc K] supField S :=
          { toFun := fun x ↦ ⟨x.1, x.2⟩
            invFun := fun x ↦ ⟨x.1, x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            commutes' := fun _ ↦ rfl }
        rw [← e.toLinearEquiv.finrank_eq]
        exact Module.finrank_mul_finrank (RatFunc K) (Bu u) HS_Bu
      rw [← hmul_cons, hfin_eq, hsup_Bu, hdeg_u,
        show finrank (RatFunc K) (Bu u) *
            (qDeg ^ (∑ k ∈ Finset.range n, d ^ k) * finrank (Bu u) HS_Bu) =
            (finrank (RatFunc K) (Bu u) * finrank (Bu u) HS_Bu) *
              qDeg ^ (∑ k ∈ Finset.range n, d ^ k) by ring,
        hmul_S, ihS, Finset.card_cons, pow_succ, mul_assoc]
  have huniv := hsup_finrank Finset.univ
  rw [htop, IntermediateField.finrank_top', Finset.card_univ, hcard_R1, ← pow_mul, ← pow_succ',
    show (∑ k ∈ Finset.range n, d ^ k) * d + 1 = ∑ k ∈ Finset.range (n + 1), d ^ k by
      rw [Finset.sum_range_succ' (fun k ↦ d ^ k) n, Finset.sum_mul, pow_zero]
      simp_rw [← pow_succ]] at huniv
  exact huniv

/-- **Exact geometric tower degree over algebraically closed fields**: for $(p, q)$ a rational map
pair of formal degree $d \ge 1$ over an algebraically closed field $K$ with $W(p, q) \ne 0$ and
pairwise disjoint, injective postcritical orbits on $\mathbb{P}^1(K)$, in any overfield
$E / \mathrm{RatFunc}\,K$ in which $F_1$ and $F_n$ split, the degree of
$E_n = (\mathrm{RatFunc}\,K)(F_n^{-1}(0))$ over `RatFunc K` equals
$[E_1 : \mathrm{RatFunc}\,K]^{\sum_{k < n} d^k}$. -/
theorem finrank_adjoin_rootSet_iteratedPreimagePoly_of_disjoint_critOrbits
    {K : Type*} [Field K] [IsAlgClosed K]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0)
    (hdisj : ∀ a ∈ criticalPointsP1 d p q K, ∀ b ∈ criticalPointsP1 d p q K,
      ∀ m n : ℕ, (evalP1 K d p q)^[m] a = (evalP1 K d p q)^[n] b ↔ m = n ∧ a = b)
    (n : ℕ) {E : Type*} [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E]
    (hsplit1 : ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits)
    (hsplit : ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    finrank (RatFunc K)
        (IntermediateField.adjoin (RatFunc K)
          ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).rootSet E)) =
      (finrank (RatFunc K)
        (IntermediateField.adjoin (RatFunc K)
          ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E))) ^
        (∑ k ∈ Finset.range n, d ^ k) := by
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  induction n generalizing E with
  | zero =>
    have hbot : IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p q 0 (RatFunc.X : RatFunc K)).rootSet E) = ⊥ := by
      rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
      intro z hz
      have hz0 := aeval_eq_zero_of_mem_rootSet hz
      rw [iteratedPreimagePoly_zero, map_sub, aeval_X, aeval_C, sub_eq_zero] at hz0
      rw [hz0]; exact (⊥ : IntermediateField (RatFunc K) E).algebraMap_mem _
    rw [hbot, IntermediateField.finrank_bot, Finset.range_zero, Finset.sum_empty, pow_zero]
  | succ n ih =>
    set Fn1 := iteratedPreimagePoly d p q (n + 1) (RatFunc.X : RatFunc K)
    set F1 := iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)
    set M := IntermediateField.adjoin (RatFunc K) (Fn1.rootSet E)
    have hsfM : IsSplittingField (RatFunc K) M Fn1 :=
      IntermediateField.adjoin_rootSet_isSplittingField hsplit
    have _ : FiniteDimensional (RatFunc K) M := IsSplittingField.finiteDimensional M Fn1
    have _ : Normal (RatFunc K) M := Normal.of_isSplittingField Fn1
    have hsep_n1 := separable_iteratedPreimagePoly_of_wronskian_ne_zero hd h hW (n + 1) ht
    have _ : Algebra.IsSeparable (RatFunc K) M :=
      (IntermediateField.isSeparable_adjoin_iff_isSeparable (RatFunc K) E).mpr fun x hx ↦
        hsep_n1.of_dvd (minpoly.dvd (RatFunc K) x (aeval_eq_zero_of_mem_rootSet hx))
    have hsplit_M_n1 : (Fn1.map (algebraMap (RatFunc K) M)).Splits := hsfM.splits
    have hM_top : IntermediateField.adjoin (RatFunc K) (Fn1.rootSet M) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨z, hz⟩ _
      have hsub : M ≤ (IntermediateField.adjoin (RatFunc K) (Fn1.rootSet M)).map M.val := by
        refine IntermediateField.adjoin_le_iff.mpr fun w hw ↦ ?_
        have hw_mem : w ∈ M := IntermediateField.subset_adjoin (RatFunc K) (Fn1.rootSet E) hw
        have hwM : (⟨w, hw_mem⟩ : M) ∈ Fn1.rootSet M :=
          (mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h (n + 1) ht)).mpr <| by
            apply M.val.injective
            change M.val (aeval (⟨w, hw_mem⟩ : M) Fn1) = 0
            rw [← aeval_algHom_apply M.val]
            exact aeval_eq_zero_of_mem_rootSet hw
        exact ⟨⟨w, hw_mem⟩,
          IntermediateField.subset_adjoin (RatFunc K) (Fn1.rootSet M) hwM, rfl⟩
      obtain ⟨y, hy, hyz⟩ := hsub hz
      exact (Subtype.ext hyz : y = ⟨z, hz⟩) ▸ hy
    have hsplit_M_1 : (F1.map (algebraMap (RatFunc K) M)).Splits :=
      splits_iteratedPreimagePoly_one_of_splits (by omega) h n ht hsplit_M_n1
    set E1_E := IntermediateField.adjoin (RatFunc K) (F1.rootSet E)
    set E1_M := IntermediateField.adjoin (RatFunc K) (F1.rootSet M)
    have _ : IsSplittingField (RatFunc K) E1_E F1 :=
      IntermediateField.adjoin_rootSet_isSplittingField hsplit1
    have _ : IsSplittingField (RatFunc K) E1_M F1 :=
      IntermediateField.adjoin_rootSet_isSplittingField hsplit_M_1
    have hcard_E1 : finrank (RatFunc K) E1_M = finrank (RatFunc K) E1_E :=
      ((IsSplittingField.algEquiv E1_M F1).trans
        (IsSplittingField.algEquiv E1_E F1).symm).toLinearEquiv.finrank_eq
    rw [← hcard_E1]
    exact finrank_adjoin_rootSet_succ_aux hd h hW hdisj n ih hsplit_M_n1 hM_top

end GeometricTower

end Polynomial
