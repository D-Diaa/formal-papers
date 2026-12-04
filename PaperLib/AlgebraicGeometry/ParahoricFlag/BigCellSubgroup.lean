module

public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Representation.ExteriorStabilizer.Character
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction

/-!
# Closed-Subgroup Pullback of Dynamic Big Cell Points

For a finite-type commutative Hopf algebra `H` over a field `k`, a cocharacter
`l : H →ₐc[k] LaurentPolynomial k`, and a closed subgroup `Z = Spec (H ⧸ I)` through which `l`
factors, an `A`-point of `Z` whose ambient image lies in `U(l⁻¹)(A) · P(l)(A)` already lies in
`U_Z(l_Z⁻¹)(A) · P_Z(l_Z)(A)`.

The proof uses Chevalley's exterior-line stabilizer theorem
(`TauCeti.HopfIdeal.exists_finite_subcomodule_exteriorPower_line_stabilizer`) to realize `Z` as
the stabilizer of a one-dimensional `l`-weight line `L ⊆ ⋀^d V`. Choosing an `l`-weight basis of
`⋀^d V` containing a generator of `L` maps `G` to `GL_N` intertwining `l` with the diagonal
weight cocharacter, where block-triangularity of `U(l⁻¹)` and `P(l)` forces the `P(l)`-factor to
stabilize `L` by downward induction on weights.

## Main declarations

* `AlgebraicGeometry.Parahoric.dynamicBigCell_closedSubgroup_pullback`: closed-subgroup pullback
  criterion for points in the dynamic big cell.
-/

public section

open CategoryTheory WithConv TauCeti
open scoped TensorProduct Pointwise DirectSum

namespace AlgebraicGeometry.Parahoric

universe u

section Helpers

attribute [local instance] Classical.decEq

/-- Evaluating `GeneralLinear.weightCocharacter w` on a generic matrix entry `(i, j)` gives
`LaurentPolynomial.T (w i)` on the diagonal and `0` off the diagonal. -/
private theorem weightCocharacter_X {k : Type u} [CommRing k] {N : ℕ} (w : Fin N → ℤ)
    (i j : Fin N) :
    GeneralLinear.weightCocharacter (R := k) w
        (GeneralLinear.coordinateHopfAlgebraAlgEquiv k N
          (GeneralLinear.coordinateRingMap k N (MvPolynomial.X (i, j)))) =
      if i = j then LaurentPolynomial.T (w i) else 0 := by
  let idPt : WithConv (LaurentPolynomial k →ₐ[k] LaurentPolynomial k) :=
    toConv (AlgHom.id k (LaurentPolynomial k))
  have hmap := congrArg (GeneralLinear.pointsMulEquiv (R := k) (A := LaurentPolynomial k) N)
    (GeneralLinear.mapDomain_weightCocharacter (R := k) (A := LaurentPolynomial k) w idPt)
  have hentry := congrArg
    (fun M : GL (Fin N) (LaurentPolynomial k) ↦
      (M : Matrix (Fin N) (Fin N) (LaurentPolynomial k)) i j) hmap
  rw [GeneralLinear.pointsMulEquiv_weightCocharacterPoints, diagGL_coe] at hentry
  have hunit : MultiplicativeGroup.pointsMulEquiv (R := k) (A := LaurentPolynomial k) idPt =
      LaurentPolynomial.genericUnit k := by
    ext
    simp [idPt, MultiplicativeGroup.pointsMulEquiv_apply, laurentEvalEquiv_symm_apply,
      LaurentPolynomial.genericUnit_val]
  rw [hunit] at hentry
  have hlhs :
      (GeneralLinear.pointsMulEquiv (R := k) (A := LaurentPolynomial k) N
          (BialgHom.mapDomain (GeneralLinear.weightCocharacter (R := k) w) idPt) :
        Matrix (Fin N) (Fin N) (LaurentPolynomial k)) i j =
      GeneralLinear.weightCocharacter (R := k) w
        (GeneralLinear.coordinateHopfAlgebraAlgEquiv k N
          (GeneralLinear.coordinateRingMap k N (MvPolynomial.X (i, j)))) := by
    rw [GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointToGeneralLinear_apply,
      BialgHom.mapDomain_apply_apply]
    rfl
  rw [hlhs] at hentry
  rw [hentry, Matrix.diagonal_apply]
  split_ifs with hij
  · rw [GeneralLinear.weightDiagonalUnits_apply, LaurentPolynomial.genericUnit_zpow_val]
  · rfl

/-- Given a finite-dimensional comodule `W` over `H`, a cocharacter `l`, and a nonzero vector `v₀`
in a weight space of `l`, there exists a finite `l`-weight basis of `W` containing `v₀`. -/
private theorem exists_weightBasis_containing {k : Type u} [Field k]
    {H : Type u} [CommRing H] [HopfAlgebra k H]
    {W : Type u} [AddCommGroup W] [Module k W] [Comodule k H W] [Module.Finite k W]
    (l : H →ₐc[k] LaurentPolynomial k) (n₀ : ℤ) (v₀ : W) (hv₀_ne : v₀ ≠ 0)
    (hv₀_mem : v₀ ∈ DiagonalizableGroup.weightSpace W
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l).toCoalgHom
      (Multiplicative.ofAdd n₀)) :
    ∃ (N : ℕ) (b : Module.Basis (Fin N) k W) (w : Fin N → ℤ) (i₀ : Fin N),
      b i₀ = v₀ ∧
        ∀ i, b i ∈ DiagonalizableGroup.weightSpace W
          ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l).toCoalgHom
          (Multiplicative.ofAdd (w i)) := by
  let π := (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l
  let S : Multiplicative ℤ → Submodule k W := DiagonalizableGroup.weightSpace W π.toCoalgHom
  let α₀ : Multiplicative ℤ := Multiplicative.ofAdd n₀
  let v₀' : S α₀ := ⟨v₀, hv₀_mem⟩
  have hv₀'_ne : v₀' ≠ 0 := fun h ↦ hv₀_ne (congrArg Subtype.val h)
  let L' : Submodule k (S α₀) := Submodule.span k (Set.range fun _ : Unit ↦ v₀')
  obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl L'
  have hliL : LinearIndependent k (fun _ : Unit ↦ v₀') :=
    linearIndependent_unique_iff.mpr hv₀'_ne
  let bL : Module.Basis Unit k L' := Module.Basis.span hliL
  have hbL_val : (bL () : S α₀) = v₀' :=
    congrArg Subtype.val (Module.Basis.span_apply hliL ())
  let bC : Module.Basis (Fin (Module.finrank k C)) k C := Module.finBasis k C
  let b0Sum : Module.Basis (Unit ⊕ Fin (Module.finrank k C)) k (S α₀) :=
    (bL.prod bC).map (Submodule.prodEquivOfIsCompl L' C hcompl)
  have hb0Sum_inl : b0Sum (Sum.inl ()) = v₀' := by
    simp [b0Sum, hbL_val]
  have hcard0 : Fintype.card (Unit ⊕ Fin (Module.finrank k C)) = Module.finrank k (S α₀) :=
    (Module.finrank_eq_card_basis b0Sum).symm
  let e0 : (Unit ⊕ Fin (Module.finrank k C)) ≃ Fin (Module.finrank k (S α₀)) :=
    Fintype.equivFinOfCardEq hcard0
  let b0 : Module.Basis (Fin (Module.finrank k (S α₀))) k (S α₀) := b0Sum.reindex e0
  let j₀ : Fin (Module.finrank k (S α₀)) := e0 (Sum.inl ())
  have hb0_j₀ : b0 j₀ = v₀' := by
    simp [b0, j₀, hb0Sum_inl]
  let : DecidableEq (Multiplicative ℤ) := Classical.decEq _
  let bFam : ∀ α : Multiplicative ℤ, Module.Basis (Fin (Module.finrank k (S α))) k (S α) :=
    fun α ↦
      if h : α = α₀ then
        (b0.map (LinearEquiv.ofEq (S α₀) (S α) (congrArg S h.symm))).reindex
          (finCongr (congrArg (fun β ↦ Module.finrank k (S β)) h.symm))
      else
        Module.finBasis k (S α)
  let hint := DiagonalizableGroup.isInternal_weightSpace W π.toCoalgHom
  let bCol : Module.Basis (Σ α : Multiplicative ℤ, Fin (Module.finrank k (S α))) k W :=
    hint.collectedBasis bFam
  have hfin : Finite (Σ α : Multiplicative ℤ, Fin (Module.finrank k (S α))) :=
    Module.Finite.finite_basis bCol
  let : Fintype (Σ α : Multiplicative ℤ, Fin (Module.finrank k (S α))) := Fintype.ofFinite _
  let e := Fintype.equivFin (Σ α : Multiplicative ℤ, Fin (Module.finrank k (S α)))
  let b := bCol.reindex e
  let w : Fin (Fintype.card _) → ℤ := fun i ↦ (e.symm i).1.toAdd
  let i₀ := e ⟨α₀, j₀⟩
  refine ⟨_, b, w, i₀, ?_, ?_⟩
  · have hmem : b i₀ = bCol ⟨α₀, j₀⟩ := by
      simp [b, i₀]
    rw [hmem, DirectSum.IsInternal.collectedBasis_coe]
    change ((bFam α₀ j₀ : S α₀) : W) = v₀
    have hfam : bFam α₀ j₀ = v₀' := by
      simp [bFam, hb0_j₀]
    rw [hfam]
  · intro i
    have hbmem : bCol (e.symm i) ∈ S (e.symm i).1 :=
      DirectSum.IsInternal.collectedBasis_mem hint bFam (e.symm i)
    simpa only [b, Module.Basis.reindex_apply, w, ofAdd_toAdd] using hbmem

/-- In a weight basis for `l`, the representation coordinate bialgebra map intertwines `l` with
`GeneralLinear.weightCocharacter w`. -/
private theorem comp_coordinateBialgHom_eq_weightCocharacter {k : Type u} [Field k]
    {H : Type u} [CommRing H] [HopfAlgebra k H]
    {W : Type u} [AddCommGroup W] [Module k W] [Comodule k H W]
    (l : H →ₐc[k] LaurentPolynomial k) {N : ℕ} (b : Module.Basis (Fin N) k W)
    (w : Fin N → ℤ)
    (hw : ∀ j, b j ∈ DiagonalizableGroup.weightSpace W
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l).toCoalgHom
      (Multiplicative.ofAdd (w j))) :
    l.comp (Comodule.coordinateBialgHom (H := H) b) =
      GeneralLinear.weightCocharacter (R := k) w := by
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ
  let π := e.toBialgHom.comp l
  apply GeneralLinear.coordinateHopfAlgebra_bialgHom_ext k N
  intro i j
  rw [BialgHom.comp_apply, Comodule.coordinateBialgHom_X, weightCocharacter_X]
  have hmc : π (Comodule.coefficientMatrix (C := H) b i j) =
      b.coord i (b j) • MonoidAlgebra.single (Multiplicative.ofAdd (w j)) (1 : k) := by
    rw [Comodule.coefficientMatrix_apply]
    exact DiagonalizableGroup.map_matrixCoefficient_of_mem_weightSpace π.toCoalgHom (hw j)
      (b.coord i)
  apply e.injective
  change π (Comodule.coefficientMatrix (C := H) b i j) =
    e (if i = j then LaurentPolynomial.T (w i) else 0)
  rw [hmc]
  by_cases hij : i = j
  · subst hij
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      one_smul, ↓reduceIte]
    exact (AddMonoidAlgebra.toMultiplicativeBialgEquiv_single (R := k) (A := k) (M := ℤ)
      (w i) 1).symm
  · simp [Module.Basis.coord_apply, Module.Basis.repr_self, hij]

/-- In a weight basis for `l`, the representation coordinate bialgebra map intertwines
`l.oppositeCocharacter` with `GeneralLinear.weightCocharacter (-w)`. -/
private theorem oppositeCocharacter_comp_coordinateBialgHom_eq_weightCocharacter
    {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    {W : Type u} [AddCommGroup W] [Module k W] [Comodule k H W]
    (l : H →ₐc[k] LaurentPolynomial k) {N : ℕ} (b : Module.Basis (Fin N) k W)
    (w : Fin N → ℤ)
    (hw : ∀ j, b j ∈ DiagonalizableGroup.weightSpace W
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l).toCoalgHom
      (Multiplicative.ofAdd (w j))) :
    l.oppositeCocharacter.comp (Comodule.coordinateBialgHom (H := H) b) =
      GeneralLinear.weightCocharacter (R := k) (-w) := by
  have hl := comp_coordinateBialgHom_eq_weightCocharacter l b w hw
  apply GeneralLinear.coordinateHopfAlgebra_bialgHom_ext k N
  intro i j
  rw [BialgHom.comp_apply, BialgHom.oppositeCocharacter_apply, ← BialgHom.comp_apply, hl,
    weightCocharacter_X, weightCocharacter_X]
  split_ifs with hij
  · simp [Pi.neg_apply]
  · simp

/-- If `U` is strictly lower-triangular with unit diagonal blocks for weights `w` (meaning
`w i > w j → U i j = 0` and `w i = w j → U i j = δ_{i,j}`), `P` is upper-triangular for `w`
(`w i < w j → P i j = 0`), and `(U * P) k i₀ = 0` for all `k ≠ i₀`, then `P k i₀ = 0` for all
`k ≠ i₀`. -/
private theorem matrix_col_zero_of_unipotent_mul_parabolic {A : Type u} [CommRing A] {N : ℕ}
    (w : Fin N → ℤ) (U P : Matrix (Fin N) (Fin N) A) (i₀ : Fin N)
    (hU_tri : ∀ i j, w j < w i → U i j = 0)
    (hU_diag : ∀ i j, w i = w j → U i j = (1 : Matrix (Fin N) (Fin N) A) i j)
    (hP_tri : ∀ i j, w i < w j → P i j = 0)
    (hUP : ∀ k, k ≠ i₀ → (U * P) k i₀ = 0) :
    ∀ k, k ≠ i₀ → P k i₀ = 0 := by
  have hstep : ∀ k, k ≠ i₀ → (∀ j, w k < w j → P j i₀ = 0) → P k i₀ = 0 := by
    intro k hk hgt
    have hsum : (U * P) k i₀ = P k i₀ := by
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · rw [hU_diag k k rfl, Matrix.one_apply_eq, one_mul]
      · intro j _ hjk
        rcases lt_trichotomy (w j) (w k) with hlt | heq | hlt
        · rw [hU_tri k j hlt, zero_mul]
        · rw [hU_diag k j heq.symm, Matrix.one_apply_ne (Ne.symm hjk), zero_mul]
        · rw [hgt j hlt, mul_zero]
      · intro hk_mem
        exact (hk_mem (Finset.mem_univ k)).elim
    rw [← hsum]
    exact hUP k hk
  have hgt_all : ∀ n : ℕ, ∀ k : Fin N, w i₀ < w k →
      (Finset.univ.filter fun j : Fin N ↦ w k < w j).card ≤ n → P k i₀ = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk hcard
      apply hstep k (fun h ↦ by subst h; exact lt_irrefl _ hk)
      intro j hj
      have hmem : j ∈ Finset.univ.filter fun j : Fin N ↦ w k < w j := by
        simp [hj]
      have hpos := Finset.card_pos.mpr ⟨j, hmem⟩
      omega
    | succ n ih =>
      intro k hk hcard
      apply hstep k (fun h ↦ by subst h; exact lt_irrefl _ hk)
      intro j hj
      apply ih j (lt_trans hk hj)
      have hssub : (Finset.univ.filter fun m : Fin N ↦ w j < w m) ⊂
          (Finset.univ.filter fun m : Fin N ↦ w k < w m) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun m hm ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          exact lt_trans hj hm
        · have hj_mem : j ∈ Finset.univ.filter fun m : Fin N ↦ w k < w m := by simp [hj]
          rw [← heq] at hj_mem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj_mem
          exact lt_irrefl _ hj_mem
      have hlt_card := Finset.card_lt_card hssub
      omega
  intro k hk
  rcases lt_trichotomy (w k) (w i₀) with hlt | heq | hgt
  · exact hP_tri k i₀ hlt
  · apply hstep k hk
    intro j hj
    exact hgt_all N j (heq ▸ hj) (le_trans (Finset.card_le_univ _) (by simp))
  · exact hgt_all N k hgt (le_trans (Finset.card_le_univ _) (by simp))

/-- In any finite-dimensional comodule `W` with a one-dimensional `l`-weight line `L`, if
`u ∈ U(l⁻¹)(A)` and `p ∈ P(l)(A)` satisfy that `u * p` stabilizes `L ⊗_k A`, then `p` already
stabilizes `L ⊗_k A`. -/
private theorem parabolic_stabilizes_weight_line {k : Type u} [Field k]
    {H : Type u} [CommRing H] [HopfAlgebra k H]
    {W : Type u} [AddCommGroup W] [Module k W] [Comodule k H W] [Module.Finite k W]
    (l : H →ₐc[k] LaurentPolynomial k) (L : Submodule k W) (hLdim : Module.finrank k L = 1)
    (n₀ : ℤ)
    (hL_wt : L ≤ DiagonalizableGroup.weightSpace W
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l).toCoalgHom
      (Multiplicative.ofAdd n₀))
    {A : Type u} [CommRing A] [Algebra k A]
    {u p : WithConv (H →ₐ[k] A)}
    (hu : u ∈ TauCeti.Cocharacter.unipotent A l.oppositeCocharacter)
    (hp : p ∈ TauCeti.Cocharacter.parabolic A l)
    (hup_stab : (L.baseChange A).map (Comodule.endOfPoint W (u * p).ofConv) = L.baseChange A) :
    (L.baseChange A).map (Comodule.endOfPoint W p.ofConv) = L.baseChange A := by
  have hL_nontriv : ∃ v₀ ∈ L, v₀ ≠ 0 := by
    by_contra h
    push Not at h
    have hbot : L = ⊥ := eq_bot_iff.mpr h
    rw [hbot, finrank_bot] at hLdim
    omega
  obtain ⟨v₀, hv₀L, hv₀_ne⟩ := hL_nontriv
  have hL_span : L = Submodule.span k {v₀} := by
    have hle : Submodule.span k {v₀} ≤ L :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀L)
    have hfin_span : Module.finrank k (Submodule.span k {v₀}) = 1 :=
      finrank_span_singleton hv₀_ne
    exact (Submodule.eq_of_le_of_finrank_eq hle (hfin_span.trans hLdim.symm)).symm
  obtain ⟨N, b, w, i₀, hbi₀, hbw⟩ := exists_weightBasis_containing l n₀ v₀ hv₀_ne (hL_wt hv₀L)
  let f : GeneralLinear.coordinateHopfAlgebra k N →ₐc[k] H :=
    Comodule.coordinateBialgHom (H := H) b
  have hlf : l.comp f = GeneralLinear.weightCocharacter (R := k) w :=
    comp_coordinateBialgHom_eq_weightCocharacter l b w hbw
  have hlf_opp : l.oppositeCocharacter.comp f = GeneralLinear.weightCocharacter (R := k) (-w) :=
    oppositeCocharacter_comp_coordinateBialgHom_eq_weightCocharacter l b w hbw
  let Ugl : GL (Fin N) A := GeneralLinear.pointsMulEquiv N (BialgHom.mapDomain f u)
  let Pgl : GL (Fin N) A := GeneralLinear.pointsMulEquiv N (BialgHom.mapDomain f p)
  let U : Matrix (Fin N) (Fin N) A := (Ugl : Matrix (Fin N) (Fin N) A)
  let P : Matrix (Fin N) (Fin N) A := (Pgl : Matrix (Fin N) (Fin N) A)
  have htoMat (g : WithConv (H →ₐ[k] A)) :
      LinearMap.toMatrix (b.baseChange A) (b.baseChange A) (Comodule.endOfPoint W g.ofConv) =
        (GeneralLinear.pointsMulEquiv N (BialgHom.mapDomain f g) : Matrix (Fin N) (Fin N) A) := by
    rw [Comodule.toMatrix_endOfPoint, BialgHom.mapDomain_apply]
    exact (AlgHom.pointsMulEquiv_comp_coordinateBialgHom g.ofConv b).symm
  have hP_mem : BialgHom.mapDomain f p ∈
      TauCeti.Cocharacter.parabolic A (GeneralLinear.weightCocharacter (R := k) w) := by
    rw [← hlf]
    exact BialgHom.mapDomain_mem_parabolic f l hp
  have hU_mem : BialgHom.mapDomain f u ∈
      TauCeti.Cocharacter.unipotent A (GeneralLinear.weightCocharacter (R := k) (-w)) := by
    rw [← hlf_opp]
    exact BialgHom.mapDomain_mem_unipotent f l.oppositeCocharacter hu
  have hP_tri : ∀ i j, w i < w j → P i j = 0 := by
    intro i j hij
    have hbt := (GeneralLinear.Dynamic.mem_parabolic_weightCocharacter_iff w _).mp hP_mem
    exact hbt (OrderDual.toDual_lt_toDual.mpr hij)
  have hU_spec := (GeneralLinear.Dynamic.mem_unipotent_weightCocharacter_iff (-w) _).mp hU_mem
  have hU_tri : ∀ i j, w j < w i → U i j = 0 := by
    intro i j hij
    exact hU_spec.1 (OrderDual.toDual_lt_toDual.mpr (by simp [hij]))
  have hU_diag : ∀ i j, w i = w j → U i j = (1 : Matrix (Fin N) (Fin N) A) i j := by
    intro i j hij
    exact hU_spec.2 i j (by simp [hij])
  have hLbase : L.baseChange A = Submodule.span A {b.baseChange A i₀} := by
    rw [hL_span, Submodule.baseChange_span, Set.image_singleton, Module.Basis.baseChange_apply,
      hbi₀]
    rfl
  have hUP_col : ∀ k_idx, k_idx ≠ i₀ → (U * P) k_idx i₀ = 0 := by
    intro k_idx hk_idx
    have hmem : Comodule.endOfPoint W (u * p).ofConv (b.baseChange A i₀) ∈
        Submodule.span A {b.baseChange A i₀} := by
      rw [← hLbase, ← hup_stab]
      exact Submodule.mem_map_of_mem (by rw [hLbase]; exact Submodule.subset_span rfl)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hmat_mul : LinearMap.toMatrix (b.baseChange A) (b.baseChange A)
        (Comodule.endOfPoint W (u * p).ofConv) = U * P := by
      rw [htoMat, map_mul, map_mul, Matrix.GeneralLinearGroup.coe_mul]
    have hrepr := congrArg (fun x ↦ (b.baseChange A).repr x k_idx) hc
    rw [← LinearMap.toMatrix_apply, hmat_mul] at hrepr
    rw [← hrepr, map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hk_idx, smul_zero]
  have hP_col : ∀ k_idx, k_idx ≠ i₀ → P k_idx i₀ = 0 :=
    matrix_col_zero_of_unipotent_mul_parabolic w U P i₀ hU_tri hU_diag hP_tri hUP_col
  have hPend : Comodule.endOfPoint W p.ofConv (b.baseChange A i₀) =
      P i₀ i₀ • b.baseChange A i₀ := by
    rw [← (b.baseChange A).sum_repr (Comodule.endOfPoint W p.ofConv (b.baseChange A i₀))]
    rw [Finset.sum_eq_single i₀]
    · rw [← LinearMap.toMatrix_apply, htoMat]
    · intro k_idx _ hk_idx
      rw [← LinearMap.toMatrix_apply, htoMat]
      change P k_idx i₀ • b.baseChange A k_idx = 0
      rw [hP_col k_idx hk_idx, zero_smul]
    · intro h
      exact (h (Finset.mem_univ i₀)).elim
  have hP_inv_mul :
      ((Pgl⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A) i₀ i₀ * P i₀ i₀ = 1 := by
    have h1 := congrArg (fun M : GL (Fin N) A ↦ (M : Matrix (Fin N) (Fin N) A) i₀ i₀)
      (inv_mul_cancel Pgl)
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_one, Matrix.mul_apply,
      Matrix.one_apply_eq, Finset.sum_eq_single i₀] at h1
    · exact h1
    · intro k_idx _ hk_idx
      change ((Pgl⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A) i₀ k_idx * P k_idx i₀ = 0
      rw [hP_col k_idx hk_idx, mul_zero]
    · intro h
      exact (h (Finset.mem_univ i₀)).elim
  rw [hLbase]
  apply le_antisymm
  · rw [Submodule.map_span_le]
    rintro _ rfl
    rw [hPend]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨((Pgl⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A) i₀ i₀ • b.baseChange A i₀,
      Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
    rw [map_smul, hPend, smul_smul, hP_inv_mul, one_smul]

/-- Pushing a subgroup character weight space forward along a cocharacter factoring through the
closed subgroup places it inside a single diagonalizable weight space for the cocharacter. -/
private theorem weightSpace_le_of_hopfIdeal_weightSpace {k : Type u} [Field k]
    {H : Type u} [CommRing H] [HopfAlgebra k H]
    {W : Type u} [AddCommGroup W] [Module k W] [Comodule k H W]
    (I : HopfIdeal k H) (l : H →ₐc[k] LaurentPolynomial k)
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom)
    (L : Submodule k W) (χ : GroupLike k (H ⧸ I.toIdeal))
    (hLχ : L ≤ I.weightSpace W χ) :
    ∃ n₀ : ℤ, L ≤ DiagonalizableGroup.weightSpace W
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l).toCoalgHom
      (Multiplicative.ofAdd n₀) := by
  let φ : H →ₐc[k] H ⧸ I.toIdeal := Bialgebra.Quotient.mkBialgHom I.toIdeal
  let lZ : (H ⧸ I.toIdeal) →ₐc[k] LaurentPolynomial k :=
    Bialgebra.Quotient.liftBialgHom I.toIdeal l hI
  have hlZ : lZ.comp φ = l := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom I.toIdeal l hI
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ
  let π : H →ₐc[k] MonoidAlgebra k (Multiplicative ℤ) := e.toBialgHom.comp l
  let πZ : (H ⧸ I.toIdeal) →ₐc[k] MonoidAlgebra k (Multiplicative ℤ) := e.toBialgHom.comp lZ
  have hπZ : πZ.comp φ = π := by
    rw [BialgHom.comp_assoc, hlZ]
  let χ' : GroupLike k (MonoidAlgebra k (Multiplicative ℤ)) := πZ.mapGroupLike χ
  let α₀ : Multiplicative ℤ := TauCeti.MonoidAlgebra.groupLikeEquiv (R := k) χ'
  have hχ'_val : πZ χ.val = MonoidAlgebra.single α₀ (1 : k) := by
    rw [← BialgHom.val_mapGroupLike πZ χ]
    exact (TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff (R := k) χ' α₀).mp rfl
  refine ⟨α₀.toAdd, ?_⟩
  rw [ofAdd_toAdd]
  intro v hv
  have hvI := TauCeti.HopfIdeal.mem_weightSpace.mp (hLχ hv)
  rw [DiagonalizableGroup.mem_weightSpace, ← LinearMap.lTensor_def]
  have hcomp : π.toCoalgHom.toLinearMap =
      πZ.toCoalgHom.toLinearMap ∘ₗ (Ideal.Quotient.mkₐ k I.toIdeal).toLinearMap :=
    LinearMap.ext fun x ↦ (BialgHom.congr_fun hπZ x).symm
  rw [hcomp, LinearMap.lTensor_comp_apply, LinearMap.lTensor_def, LinearMap.lTensor_def, hvI,
    TensorProduct.map_tmul]
  exact congrArg (v ⊗ₜ[k] ·) hχ'_val

end Helpers

section Pullback

attribute [local instance] TauCeti.Comodule.exteriorPower

/-- **Closed-subgroup pullback of dynamic big cell points**: for a finite-type commutative Hopf
algebra `H` over a field `k`, a cocharacter `l` factoring through a closed subgroup
`Z = Spec (H ⧸ I)`, and any commutative `k`-algebra `A`, an `A`-point of `Z` whose ambient image
lies in `U(l⁻¹)(A) · P(l)(A)` already lies in `U_Z(l_Z⁻¹)(A) · P_Z(l_Z)(A)`. -/
theorem dynamicBigCell_closedSubgroup_pullback (k : Type u) [Field k]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k)
    (l : H →ₐc[k] LaurentPolynomial k)
    (I : HopfIdeal k H) (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom)
    (A : Type u) [CommRing A] [Algebra k A]
    (z : WithConv ((H ⧸ I.toIdeal) →ₐ[k] A))
    (hz : BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) z ∈
      (TauCeti.Cocharacter.unipotent A l.oppositeCocharacter : Set (WithConv (H →ₐ[k] A))) *
        (TauCeti.Cocharacter.parabolic A l : Set (WithConv (H →ₐ[k] A)))) :
    z ∈
      (TauCeti.Cocharacter.unipotent A
          (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI).oppositeCocharacter :
        Set (WithConv ((H ⧸ I.toIdeal) →ₐ[k] A))) *
      (TauCeti.Cocharacter.parabolic A (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI) :
        Set (WithConv ((H ⧸ I.toIdeal) →ₐ[k] A))) := by
  let φ : H →ₐc[k] H ⧸ I.toIdeal := Bialgebra.Quotient.mkBialgHom I.toIdeal
  let lZ : (H ⧸ I.toIdeal) →ₐc[k] LaurentPolynomial k :=
    Bialgebra.Quotient.liftBialgHom I.toIdeal l hI
  have hlZ : lZ.comp φ = l := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom I.toIdeal l hI
  have hlZopp : lZ.oppositeCocharacter.comp φ = l.oppositeCocharacter := by
    apply BialgHom.ext
    intro h
    rw [BialgHom.comp_apply, BialgHom.oppositeCocharacter_apply,
      BialgHom.oppositeCocharacter_apply, ← BialgHom.comp_apply, hlZ]
  obtain ⟨u, hu, p, hp, hup⟩ := Set.mem_mul.mp hz
  have hnoeth : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  have hFG : I.toIdeal.FG := IsNoetherian.noetherian _
  obtain ⟨V, d, hV, L, hLdim, ⟨χ, hLχ, _⟩, hstab⟩ :=
    TauCeti.HopfIdeal.exists_finite_subcomodule_exteriorPower_line_stabilizer.{u, u, u}
      (H := H.obj) I hFG
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  let : Module.Finite k V := hV
  obtain ⟨n₀, hL_wt⟩ := weightSpace_le_of_hopfIdeal_weightSpace I l hI L χ hLχ
  have hup_stab :
      (L.baseChange A).map (Comodule.endOfPoint (⋀[k]^d V) (u * p).ofConv) = L.baseChange A := by
    rw [← hstab (CommAlgCat.of k A) (u * p), hup]
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    rw [BialgHom.mapDomain_apply_apply]
    change z.ofConv (Ideal.Quotient.mk I.toIdeal x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show x ∈ I.toIdeal from hx), map_zero]
  have hp_stab :
      (L.baseChange A).map (Comodule.endOfPoint (⋀[k]^d V) p.ofConv) = L.baseChange A :=
    parabolic_stabilizes_weight_line l L hLdim n₀ hL_wt hu hp hup_stab
  have hp_sub : p ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k A) :=
    (hstab (CommAlgCat.of k A) p).mpr hp_stab
  have hup_sub : u * p ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k A) :=
    (hstab (CommAlgCat.of k A) (u * p)).mpr hup_stab
  have hu_sub : u ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k A) := by
    simpa only [mul_inv_cancel_right] using Subgroup.mul_mem _ hup_sub (Subgroup.inv_mem _ hp_sub)
  have liftPt : ∀ g : WithConv (H →ₐ[k] A),
      g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k A) →
      ∃ gZ : WithConv ((H ⧸ I.toIdeal) →ₐ[k] A), BialgHom.mapDomain φ gZ = g := by
    intro g hg
    have hker : I.toIdeal ≤ RingHom.ker g.ofConv.toRingHom := by
      intro x hx
      exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H.obj I
        (CommAlgCat.of k A) g).mp hg x hx
    refine ⟨toConv (Ideal.Quotient.liftₐ I.toIdeal g.ofConv hker), ?_⟩
    apply WithConv.ext
    apply AlgHom.ext
    intro x
    rw [BialgHom.mapDomain_apply_apply]
    rfl
  obtain ⟨uZ, huZ⟩ := liftPt u hu_sub
  obtain ⟨pZ, hpZ⟩ := liftPt p hp_sub
  have hφ_surj : Function.Surjective φ := Ideal.Quotient.mk_surjective
  have huZ_mem : uZ ∈ TauCeti.Cocharacter.unipotent A lZ.oppositeCocharacter := by
    rw [BialgHom.mem_unipotent_iff_of_surjective φ hφ_surj lZ.oppositeCocharacter, hlZopp, huZ]
    exact hu
  have hpZ_mem : pZ ∈ TauCeti.Cocharacter.parabolic A lZ := by
    rw [BialgHom.mem_parabolic_iff_of_surjective φ hφ_surj lZ, hlZ, hpZ]
    exact hp
  have hmul : uZ * pZ = z := by
    apply BialgHom.mapDomain_injective_of_surjective φ hφ_surj
    rw [map_mul, huZ, hpZ, hup]
  exact Set.mem_mul.mpr ⟨uZ, huZ_mem, pZ, hpZ_mem, hmul⟩

end Pullback

end AlgebraicGeometry.Parahoric
