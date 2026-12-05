module

public import PaperLib.Algebra.GraphAlgebra.LeavittPathAlgebra
public import PaperLib.Algebra.WeightedGraphAlgebra.NormalForm.Basis
public import PaperLib.RingTheory.FilteredAlgebra.GelfandKirillov

import TauCeti.Combinatorics.Quiver.BoundedPaths

/-!
# Normal-Form Bases, Unit-Weight Equivalence, and Length Filtration for Leavitt Path Algebras

This module builds the canonical `k`-algebra equivalences between `Quiver.LeavittPathAlgebra k V`
and unit-weight / row-finite Leavitt path algebras over any finite quiver `V`, transports the
Hazrat–Preusser reduced-path basis `nodPathBasis`, and establishes the generator subspace and
normal-form length filtration `normalFormFilt` used to compute Gelfand–Kirillov dimension:

1. **Unit-weight / row-finite equivalence & basis transport**: `equivWeightedUnit`,
   `equivRowFinite`, and `nodPathBasis` (for every choice of special edges `spec`).
2. **D-path embedding & linear independence of monomials**: `monomialDPath`,
   `isNodPath_monomial_nil`, `isNodPath_monomial_cons_ne`, `isNodPath_monomial_cons_ne_spec`,
   and `linearIndependent_monomials`.
3. **Generator subspace & exhaustive finite-dimensional ring filtration**: `generatorSubspace`,
   `one_mem_generatorSubspace`, `finite_generatorSubspace`, `normalFormMonomial_mem_gen_pow`,
   `normalFormFilt`, `normalFormFilt_isRingFiltration`, `normalFormFilt_isExhaustive`, and
   `normalFormFilt_finite`.

## Main declarations

* `Quiver.LeavittPathAlgebra.equivWeightedUnit`, `Quiver.LeavittPathAlgebra.equivRowFinite`,
  `Quiver.LeavittPathAlgebra.nodPathBasis`, `Quiver.LeavittPathAlgebra.nodPathBasis_apply`.
* `Quiver.LeavittPathAlgebra.monomialDPath`, `Quiver.LeavittPathAlgebra.isNodPath_monomial_nil`,
  `Quiver.LeavittPathAlgebra.isNodPath_monomial_cons_ne`,
  `Quiver.LeavittPathAlgebra.isNodPath_monomial_cons_ne_spec`,
  `Quiver.LeavittPathAlgebra.linearIndependent_monomials`.
* `Quiver.LeavittPathAlgebra.generatorSubspace`,
  `Quiver.LeavittPathAlgebra.one_mem_generatorSubspace`,
  `Quiver.LeavittPathAlgebra.finite_generatorSubspace`,
  `Quiver.LeavittPathAlgebra.normalFormMonomial_mem_gen_pow`,
  `Quiver.LeavittPathAlgebra.normalFormFilt`,
  `Quiver.LeavittPathAlgebra.normalFormFilt_isRingFiltration`,
  `Quiver.LeavittPathAlgebra.normalFormFilt_isExhaustive`,
  `Quiver.LeavittPathAlgebra.normalFormFilt_finite`.
-/

public section

universe u v w

namespace Quiver.LeavittPathAlgebra

/-! ### 1. Equivalence with unit-weight / row-finite Leavitt path algebras and basis transport -/
section WeightedEquiv
private structure WeightedUnitWrap (k : Type w) [CommRing k] (V : Type u) [Quiver.{v} V]
    [Fintype V] where val : WeightedLeavittPathAlgebra k V (unitWeight V)

private lemma wuw_ext {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V] [Fintype V]
    {x y : WeightedUnitWrap k V} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg WeightedUnitWrap.mk h

private noncomputable instance instSemiringWUW (k : Type w) [CommRing k] (V : Type u)
    [Quiver.{v} V] [Fintype V] : Semiring (WeightedUnitWrap k V) where
  add x y := ⟨x.1 + y.1⟩; add_assoc x y z := wuw_ext (add_assoc x.1 y.1 z.1); zero := ⟨0⟩
  zero_add x := wuw_ext (zero_add x.1); add_zero x := wuw_ext (add_zero x.1)
  nsmul n x := ⟨n • x.1⟩; nsmul_zero x := wuw_ext (zero_nsmul x.1)
  nsmul_succ n x := wuw_ext (succ_nsmul x.1 n); add_comm x y := wuw_ext (add_comm x.1 y.1)
  mul x y := ⟨x.1 * y.1⟩; left_distrib x y z := wuw_ext (left_distrib x.1 y.1 z.1)
  right_distrib x y z := wuw_ext (right_distrib x.1 y.1 z.1); zero_mul x := wuw_ext (zero_mul x.1)
  mul_zero x := wuw_ext (mul_zero x.1); mul_assoc x y z := wuw_ext (mul_assoc x.1 y.1 z.1)
  one := ⟨∑ u : V, WeightedLeavittPathAlgebra.vertex u⟩
  one_mul x := wuw_ext (WeightedLeavittPathAlgebra.univVertexSum_mul x.1)
  mul_one x := wuw_ext (WeightedLeavittPathAlgebra.mul_univVertexSum x.1)

private noncomputable instance instModuleWUW (k : Type w) [CommRing k] (V : Type u)
    [Quiver.{v} V] [Fintype V] : Module k (WeightedUnitWrap k V) where
  smul r x := ⟨r • x.1⟩; one_smul x := wuw_ext (one_smul k x.1)
  zero_smul x := wuw_ext (zero_smul k x.1)
  mul_smul r s x := wuw_ext (mul_smul r s x.1); smul_zero r := wuw_ext (smul_zero r)
  smul_add r x y := wuw_ext (smul_add r x.1 y.1); add_smul r s x := wuw_ext (add_smul r s x.1)

private noncomputable instance instAlgebraWUW (k : Type w) [CommRing k] (V : Type u)
    [Quiver.{v} V] [Fintype V] : Algebra k (WeightedUnitWrap k V) :=
  Algebra.ofModule (fun r x y ↦ wuw_ext (smul_mul_assoc r x.1 y.1))
    (fun r x y ↦ wuw_ext (mul_smul_comm r x.1 y.1))

private lemma wuw_sum_val {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V] [Fintype V]
    {ι : Type*} (s : Finset ι) (f : ι → WeightedUnitWrap k V) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (⟨⟨WeightedUnitWrap.val, rfl⟩, fun _ _ ↦ rfl⟩ :
    WeightedUnitWrap k V →+ WeightedLeavittPathAlgebra k V (unitWeight V)) f s

variable (k : Type w) [CommRing k] (V : Type u) [Quiver.{v} V]

private lemma isUnitalCK_weightedUnit [Fintype V] : IsUnitalCuntzKriegerFamily (V := V)
    (fun u ↦ (⟨WeightedLeavittPathAlgebra.vertex (k := k) (w := unitWeight V) u⟩ :
      WeightedUnitWrap k V))
    (fun _ _ e ↦ ⟨WeightedLeavittPathAlgebra.ghost (k := k) (w := unitWeight V) e ⟨0, by simp⟩⟩)
    (fun _ _ e ↦
      ⟨WeightedLeavittPathAlgebra.arrow (k := k) (w := unitWeight V) e ⟨0, by simp⟩⟩) := by
  rw [isUnitalCuntzKriegerFamily_iff_sum]
  refine ⟨⟨fun u ↦ wuw_ext (WeightedLeavittPathAlgebra.vertex_mul_self u),
    fun {u v} h ↦ wuw_ext (WeightedLeavittPathAlgebra.vertex_mul_vertex_of_ne h),
    fun {u v} e ↦ ⟨wuw_ext (WeightedLeavittPathAlgebra.vertex_mul_ghost e _),
      wuw_ext (WeightedLeavittPathAlgebra.ghost_mul_vertex e _),
      wuw_ext (WeightedLeavittPathAlgebra.vertex_mul_arrow e _),
      wuw_ext (WeightedLeavittPathAlgebra.arrow_mul_vertex e _)⟩,
    fun {u v} e ↦ wuw_ext <| by
      have h := WeightedLeavittPathAlgebra.sum_ghost_mul_arrow_self (k := k) (w := unitWeight V) e
      change (∑ _ : Fin 1, _) = _ at h; rwa [Fin.sum_univ_one] at h,
    fun {u v₁ v₂} e f h ↦ wuw_ext <| by
      have h0 := WeightedLeavittPathAlgebra.sum_ghost_mul_arrow_of_ne (k := k)
        (w := unitWeight V) (u := u) (x := ⟨v₁, e⟩) (y := ⟨v₂, f⟩) h
      change (∑ _ : Fin 1, _) = 0 at h0; rwa [Fin.sum_univ_one] at h0,
    fun u hu ↦ by
      have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
      let _ := Fintype.ofFinite (Star u); rw [finsum_eq_sum_of_fintype]
      refine wuw_ext ?_; rw [wuw_sum_val]; have hw := vertexWeight_unitWeight hu
      have hck := WeightedLeavittPathAlgebra.sum_arrow_mul_ghost (k := k) (w := unitWeight V) hu
        ⟨0, hw.symm ▸ Nat.zero_lt_one⟩ ⟨0, hw.symm ▸ Nat.zero_lt_one⟩
      have hck' : (∑ x ∈ (@Set.finite_univ (Star u)
          (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset,
          WeightedLeavittPathAlgebra.arrow (k := k) (w := unitWeight V) x.2 ⟨0, by simp⟩ *
          WeightedLeavittPathAlgebra.ghost x.2 ⟨0, by simp⟩) =
          WeightedLeavittPathAlgebra.vertex u := by
        simpa only [↓reduceIte, unitWeight_apply, PNat.val_ofNat, Nat.zero_lt_one, ↓reduceDIte]
          using hck
      exact ((Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun _ _ ↦ rfl).trans hck').symm⟩,
    wuw_ext (wuw_sum_val Finset.univ _)⟩

variable [Finite V]
private noncomputable def toWUnitHom :
    LeavittPathAlgebra k V →ₙₐ[k] WeightedLeavittPathAlgebra k V (unitWeight V) :=
  let _ := Fintype.ofFinite V
  let φ := liftAlgHom k
    (fun u ↦ (⟨WeightedLeavittPathAlgebra.vertex (k := k) (w := unitWeight V) u⟩ :
      WeightedUnitWrap k V))
    (fun _ _ e ↦ ⟨WeightedLeavittPathAlgebra.ghost (k := k) (w := unitWeight V) e ⟨0, by simp⟩⟩)
    (fun _ _ e ↦ ⟨WeightedLeavittPathAlgebra.arrow (k := k) (w := unitWeight V) e ⟨0, by simp⟩⟩)
    (isUnitalCK_weightedUnit k V)
  { toFun := fun x ↦ (φ x).val, map_zero' := congrArg WeightedUnitWrap.val (map_zero φ),
    map_add' := fun x y ↦ congrArg WeightedUnitWrap.val (map_add φ x y),
    map_mul' := fun x y ↦ congrArg WeightedUnitWrap.val (map_mul φ x y),
    map_smul' := fun r x ↦ congrArg WeightedUnitWrap.val (map_smul φ r x) }

private noncomputable def fromWUnitHom :
    WeightedLeavittPathAlgebra k V (unitWeight V) →ₙₐ[k] LeavittPathAlgebra k V :=
  WeightedLeavittPathAlgebra.lift (k := k) (V := V) (w := unitWeight V)
    (vp := vertex k) (ep := fun _ _ e _ ↦ ghostArrow k e) (gp := fun _ _ e _ ↦ arrow k e)
    (h_idem := vertex_mul_self k) (h_orth := fun _ _ h ↦ vertex_mul_of_ne k h)
    (h_ve := fun _ _ e _ ↦ vertex_mul_ghostArrow k e)
    (h_ev := fun _ _ e _ ↦ ghostArrow_mul_vertex k e)
    (h_vg := fun _ _ e _ ↦ vertex_mul_arrow k e) (h_gv := fun _ _ e _ ↦ arrow_mul_vertex k e)
    (h_ck1_diag := fun _ _ e ↦ by
      change (∑ _ : Fin 1, _) = _; rw [Fin.sum_univ_one]; exact arrow_mul_ghostArrow_self k e)
    (h_ck1_off := fun _ x y h ↦ by
      change (∑ _ : Fin 1, _) = 0; rw [Fin.sum_univ_one]
      exact arrow_mul_ghostArrow_of_star_ne k x.2 y.2 h)
    (h_ck2 := fun u hu i j ↦ by
      have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
      let _ := Fintype.ofFinite (Star u); have hw := vertexWeight_unitWeight hu
      have hj0 : j.1 = 0 := Nat.lt_one_iff.mp (hw ▸ j.2)
      have hij : i = j := Fin.ext ((Nat.lt_one_iff.mp (hw ▸ i.2)).trans hj0.symm)
      simp only [hij, ↓reduceIte, hj0, unitWeight_apply, PNat.val_ofNat, Nat.zero_lt_one,
        ↓reduceDIte]
      rw [vertex_eq_sum_star k hu]
      exact Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun _ _ ↦ rfl)

private lemma toWUnitHom_vertex (u : V) :
    toWUnitHom k V (vertex k u) = WeightedLeavittPathAlgebra.vertex u := by
  let _ := Fintype.ofFinite V
  exact congrArg WeightedUnitWrap.val (liftAlgHom_vertex k _ _ _ (isUnitalCK_weightedUnit k V) u)

private lemma toWUnitHom_arrow {a b : V} (e : a ⟶ b) :
    toWUnitHom k V (arrow k e) =
      WeightedLeavittPathAlgebra.ghost (w := unitWeight V) e ⟨0, by simp⟩ := by
  let _ := Fintype.ofFinite V
  exact congrArg WeightedUnitWrap.val (liftAlgHom_arrow k _ _ _ (isUnitalCK_weightedUnit k V) e)

private lemma toWUnitHom_ghost {a b : V} (e : a ⟶ b) :
    toWUnitHom k V (ghostArrow k e) =
      WeightedLeavittPathAlgebra.arrow (w := unitWeight V) e ⟨0, by simp⟩ := by
  let _ := Fintype.ofFinite V
  exact congrArg WeightedUnitWrap.val
    (liftAlgHom_ghostArrow k _ _ _ (isUnitalCK_weightedUnit k V) e)

/-- Canonical `k`-algebra isomorphism `LeavittPathAlgebra k V ≃ₙₐ[k]
WeightedLeavittPathAlgebra k V (unitWeight V)` sending `vertex u ↦ vertex u`, `arrow e ↦ ghost e 0`,
and `ghostArrow e ↦ arrow e 0`. -/
noncomputable def equivWeightedUnit :
    LeavittPathAlgebra k V ≃ₙₐ[k] WeightedLeavittPathAlgebra k V (unitWeight V) where
  toFun := toWUnitHom k V; invFun := fromWUnitHom k V
  map_mul' := map_mul (toWUnitHom k V); map_add' := map_add (toWUnitHom k V)
  map_smul' := map_smul (toWUnitHom k V)
  left_inv x := by
    let _ := Fintype.ofFinite V; let f := (fromWUnitHom k V).comp (toWUnitHom k V)
    have hfv : ∀ u : V, f (vertex k u) = vertex k u := fun u ↦ by
      change fromWUnitHom k V (toWUnitHom k V (vertex k u)) = vertex k u
      rw [toWUnitHom_vertex]; exact WeightedLeavittPathAlgebra.lift_vertex ..
    have hf1 : f 1 = 1 := by
      rw [← (isUnitalCuntzKriegerFamily_universal k V).sum_vertex_eq_one, map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ hfv u
    let fAlg : LeavittPathAlgebra k V →ₐ[k] LeavittPathAlgebra k V :=
      { toFun := f, map_one' := hf1, map_mul' := map_mul f, map_zero' := map_zero f,
        map_add' := map_add f, commutes' := fun r ↦ by
          change f (algebraMap k _ r) = _; rw [Algebra.algebraMap_eq_smul_one, map_smul, hf1] }
    exact DFunLike.congr_fun (algHom_ext hfv
      (fun e ↦ (congrArg (fromWUnitHom k V) (toWUnitHom_arrow k V e)).trans
        (WeightedLeavittPathAlgebra.lift_ghost ..))
      (fun e ↦ (congrArg (fromWUnitHom k V) (toWUnitHom_ghost k V e)).trans
        (WeightedLeavittPathAlgebra.lift_arrow ..)) : fAlg = AlgHom.id k _) x
  right_inv y := DFunLike.congr_fun (by
    apply WeightedLeavittPathAlgebra.hom_ext
    · intro u; change toWUnitHom k V (fromWUnitHom k V _) = _
      rw [fromWUnitHom, WeightedLeavittPathAlgebra.lift_vertex, toWUnitHom_vertex]; rfl
    · intro _ _ e i; obtain rfl : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
      change toWUnitHom k V (fromWUnitHom k V _) = _
      rw [fromWUnitHom, WeightedLeavittPathAlgebra.lift_arrow, toWUnitHom_ghost]; rfl
    · intro _ _ e i; obtain rfl : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
      change toWUnitHom k V (fromWUnitHom k V _) = _
      rw [fromWUnitHom, WeightedLeavittPathAlgebra.lift_ghost, toWUnitHom_arrow]; rfl :
    (toWUnitHom k V).comp (fromWUnitHom k V) = NonUnitalAlgHom.id k _) y

@[simp, grind =] theorem equivWeightedUnit_vertex (u : V) :
    equivWeightedUnit k V (vertex k u) = WeightedLeavittPathAlgebra.vertex u :=
  toWUnitHom_vertex k V u

@[simp, grind =] theorem equivWeightedUnit_arrow {a b : V} (e : a ⟶ b) :
    equivWeightedUnit k V (arrow k e) =
      WeightedLeavittPathAlgebra.ghost (w := unitWeight V) e ⟨0, by simp⟩ :=
  toWUnitHom_arrow k V e

@[simp, grind =] theorem equivWeightedUnit_ghostArrow {a b : V} (e : a ⟶ b) :
    equivWeightedUnit k V (ghostArrow k e) =
      WeightedLeavittPathAlgebra.arrow (w := unitWeight V) e ⟨0, by simp⟩ :=
  toWUnitHom_ghost k V e

@[simp, grind =] theorem equivWeightedUnit_symm_vertex (u : V) :
    (equivWeightedUnit k V).symm (WeightedLeavittPathAlgebra.vertex u) = vertex k u :=
  WeightedLeavittPathAlgebra.lift_vertex ..

@[simp, grind =] theorem equivWeightedUnit_symm_arrow {a b : V} (e : a ⟶ b)
    (i : Fin (unitWeight V e : ℕ)) :
    (equivWeightedUnit k V).symm (WeightedLeavittPathAlgebra.arrow e i) = ghostArrow k e :=
  WeightedLeavittPathAlgebra.lift_arrow ..

@[simp, grind =] theorem equivWeightedUnit_symm_ghost {a b : V} (e : a ⟶ b)
    (i : Fin (unitWeight V e : ℕ)) :
    (equivWeightedUnit k V).symm (WeightedLeavittPathAlgebra.ghost e i) = arrow k e :=
  WeightedLeavittPathAlgebra.lift_ghost ..

/-- Canonical `k`-algebra isomorphism
`LeavittPathAlgebra k V ≃ₙₐ[k] RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def equivRowFinite :
    LeavittPathAlgebra k V ≃ₙₐ[k] RowFiniteLeavittPathAlgebra k V :=
  (equivWeightedUnit k V).trans (weightedUnitWeightEquiv k V)

@[simp, grind =] theorem equivRowFinite_vertex (u : V) :
    equivRowFinite k V (vertex k u) = RowFiniteLeavittPathAlgebra.vertex u := by
  simp [equivRowFinite]

@[simp, grind =] theorem equivRowFinite_arrow {a b : V} (e : a ⟶ b) :
    equivRowFinite k V (arrow k e) = RowFiniteLeavittPathAlgebra.ghost e := by
  change weightedUnitWeightEquiv k V (equivWeightedUnit k V (arrow k e)) = _
  rw [equivWeightedUnit_arrow, weightedUnitWeightEquiv_ghost]

@[simp, grind =] theorem equivRowFinite_ghostArrow {a b : V} (e : a ⟶ b) :
    equivRowFinite k V (ghostArrow k e) = RowFiniteLeavittPathAlgebra.arrow e := by
  change weightedUnitWeightEquiv k V (equivWeightedUnit k V (ghostArrow k e)) = _
  rw [equivWeightedUnit_ghostArrow, weightedUnitWeightEquiv_arrow]

/-- Transported Hazrat–Preusser normal-form `k`-basis of `LeavittPathAlgebra k V` for any choice of
special outgoing arrows `spec : ∀ u : V, IsRegularVertex u → Star u`. -/
noncomputable def nodPathBasis (spec : ∀ u : V, IsRegularVertex u → Star u) :
    Module.Basis (NodPath V (unitWeight V) spec) k (LeavittPathAlgebra k V) :=
  (WeightedLeavittPathAlgebra.nodPathBasis k V (unitWeight V) spec
    (fun _ hu ↦ by rw [vertexWeight_unitWeight hu]; rfl)).map
    { toFun := (equivWeightedUnit k V).symm, invFun := equivWeightedUnit k V,
      map_add' := map_add _, map_smul' := map_smul _,
      left_inv := (equivWeightedUnit k V).right_inv,
      right_inv := (equivWeightedUnit k V).left_inv }

@[simp, grind =] theorem nodPathBasis_apply (spec : ∀ u : V, IsRegularVertex u → Star u)
    (p : NodPath V (unitWeight V) spec) :
    nodPathBasis k V spec p = (equivWeightedUnit k V).symm (p.val.eval k) := by
  rw [nodPathBasis, Module.Basis.map_apply, WeightedLeavittPathAlgebra.nodPathBasis_apply]; rfl
end WeightedEquiv

section MonomialDPathEmbed
variable {V : Type u} [Quiver.{v} V]
private abbrev unitArr {a b : V} (e : a ⟶ b) : DLetter V (unitWeight V) :=
  .arrow (w := unitWeight V) e ⟨0, Nat.zero_lt_one⟩

private abbrev unitGhost {a b : V} (e : a ⟶ b) : DLetter V (unitWeight V) :=
  .ghost (w := unitWeight V) e ⟨0, Nat.zero_lt_one⟩

private lemma isLetterChain_unitArr {u : V} : ∀ {w : V} (p : Path u w),
    IsLetterChain (w := unitWeight V) u w (p.toTotalList.map fun t ↦ unitArr t.hom)
  | _, .nil => by simp
  | _, .cons p' e => by
    rw [Path.toTotalList_cons, List.map_append, List.map_singleton, isLetterChain_append]
    exact ⟨_, isLetterChain_unitArr p', ⟨rfl, rfl⟩⟩

private def pathToRealDPath {u w : V} (p : Path u w) : DPath V (unitWeight V) :=
  ⟨u, w, p.toTotalList.map fun t ↦ unitArr t.hom, isLetterChain_unitArr p⟩

private lemma pathToRealDPath_tgt {u w : V} (p : Path u w) : (pathToRealDPath p).tgt = w := rfl

private lemma pathToRealDPath_cons {u x w : V} (p : Path u x) (e : x ⟶ w) :
    pathToRealDPath (p.cons e) = (pathToRealDPath p).comp (DPath.single (unitArr e))
      ((pathToRealDPath_tgt p).trans
        ((DPath.single_src (unitArr e)).trans (DLetter.src_arrow e _)).symm) :=
  DPath.ext_of_src_letters rfl (by simp [pathToRealDPath])

/-- Double-path encoding of the normal-form monomial `τ(β) σ(α)` in `DPath V (unitWeight V)`. -/
def monomialDPath {u v w : V} (α : Path u w) (β : Path v w) : DPath V (unitWeight V) :=
  (pathToRealDPath β).comp (pathToRealDPath α).invol
    ((pathToRealDPath_tgt β).trans ((DPath.invol_src _).trans (pathToRealDPath_tgt α)).symm)

private lemma invol_pathToRealDPath_cons {u x w : V} (p : Path u x) (e : x ⟶ w) :
    (pathToRealDPath (p.cons e)).invol =
      (DPath.single (unitGhost e)).comp (pathToRealDPath p).invol
        ((DPath.single_tgt (unitGhost e)).trans ((DLetter.tgt_ghost e _).trans
          ((DPath.invol_src _).trans (pathToRealDPath_tgt p)).symm)) :=
  DPath.ext_of_src_letters ((DPath.invol_src _).trans (by rw [pathToRealDPath_tgt]; rfl)) (by
    rw [DPath.invol_letters, pathToRealDPath_cons, DPath.comp_letters, DPath.comp_letters,
      DPath.single_letters, DPath.single_letters, List.reverse_append, List.reverse_singleton,
      List.map_append, List.map_singleton, List.singleton_append, DPath.invol_letters]; rfl)

private lemma eval_monomialDPath {k : Type w} [CommRing k] [Finite V] {u v w : V}
    (α : Path u w) (β : Path v w) :
    (equivWeightedUnit k V).symm ((monomialDPath α β).eval k) = normalFormMonomial k α β := by
  have hr : ∀ {a b : V} (p : Path a b),
      (equivWeightedUnit k V).symm ((pathToRealDPath p).eval k) = ghostPath k p := fun p ↦ by
    induction p with
    | nil =>
      rw [show pathToRealDPath (.nil : Path _ _) = DPath.vertex _ from
        DPath.ext_of_src_letters rfl (by simp [pathToRealDPath]), DPath.eval_vertex,
        equivWeightedUnit_symm_vertex, ghostPath_nil]
    | cons _ e ih =>
      rw [pathToRealDPath_cons, DPath.eval_comp, DPath.eval_single, unitArr, DLetter.eval_arrow,
        map_mul, ih, equivWeightedUnit_symm_arrow, ghostPath_cons]
  have hi : ∀ {a b : V} (p : Path a b),
      (equivWeightedUnit k V).symm ((pathToRealDPath p).invol.eval k) = realPath k p := fun p ↦ by
    induction p with
    | nil =>
      rw [show pathToRealDPath (.nil : Path _ _) = DPath.vertex _ from
        DPath.ext_of_src_letters rfl (by simp [pathToRealDPath]), DPath.invol_vertex,
        DPath.eval_vertex, equivWeightedUnit_symm_vertex, realPath_nil]
    | cons _ e ih =>
      rw [invol_pathToRealDPath_cons, DPath.eval_comp, DPath.eval_single, unitGhost,
        DLetter.eval_ghost, map_mul, equivWeightedUnit_symm_ghost, ih, realPath_cons]
  rw [monomialDPath, DPath.eval_comp, map_mul, hr β, hi α, normalFormMonomial_def]

private def isArrowLetter : DLetter V (unitWeight V) → Bool
  | .arrow _ _ => true | .ghost _ _ => false

private lemma isNodPath_of_all_kind (spec : ∀ u : V, IsRegularVertex u → Star u) (b : Bool) :
    ∀ {ls : List (DLetter V (unitWeight V))}, (∀ l ∈ ls, isArrowLetter l = b) →
      ls.IsChain (fun l₁ l₂ ↦ ¬ IsForbiddenPair spec l₁ l₂)
  | [], _ => List.isChain_nil | [l], _ => List.isChain_singleton l
  | l :: l' :: _, h => by
    rw [List.isChain_cons_cons]; refine ⟨?_, isNodPath_of_all_kind spec b fun x hx ↦
      h x (List.mem_cons_of_mem _ hx)⟩
    have h1 := h l (List.mem_cons_self ..)
    have h2 := h l' (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    cases l <;> cases l' <;> cases b <;> simp [isArrowLetter] at h1 h2 ⊢

private lemma pathToRealDPath_letters_arrow {u w : V} (p : Path u w) :
    ∀ l ∈ (pathToRealDPath p).letters, isArrowLetter l = true := fun _ hl ↦ by
  rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; rfl

private lemma invol_pathToRealDPath_letters_ghost {u w : V} (p : Path u w) :
    ∀ l ∈ (pathToRealDPath p).invol.letters, isArrowLetter l = false := fun _ hl ↦ by
  rw [DPath.invol_letters, List.mem_map] at hl; rcases hl with ⟨_, hl', rfl⟩
  rw [List.mem_reverse] at hl'; rcases List.mem_map.mp hl' with ⟨_, _, rfl⟩; rfl

/-- Any monomial `σ(α)` (`β = nil`) has no forbidden pairs and embeds into `NodPath`. -/
theorem isNodPath_monomial_nil (spec : ∀ u : V, IsRegularVertex u → Star u)
    {u w : V} (α : Path u w) : IsNodPath spec (monomialDPath α Path.nil) := by
  rw [monomialDPath, isNodPath_comp_iff]
  exact ⟨(isNodPath_iff spec _).mpr (isNodPath_of_all_kind spec true
      (pathToRealDPath_letters_arrow _)), (isNodPath_iff spec _).mpr (isNodPath_of_all_kind spec
      false (invol_pathToRealDPath_letters_ghost _)),
    fun hne _ ↦ absurd (by simp [pathToRealDPath]) hne⟩

private lemma isNodPath_monomial_cons_of (spec : ∀ u : V, IsRegularVertex u → Star u)
    {u v x₁ x₂ w : V} (α' : Path u x₁) (e : x₁ ⟶ w) (β' : Path v x₂) (f : x₂ ⟶ w)
    (hpair : ¬ IsForbiddenPair spec (unitArr f) (unitGhost e)) :
    IsNodPath spec (monomialDPath (α'.cons e) (β'.cons f)) := by
  rw [monomialDPath, isNodPath_comp_iff]
  refine ⟨(isNodPath_iff spec _).mpr (isNodPath_of_all_kind spec true
      (pathToRealDPath_letters_arrow _)), (isNodPath_iff spec _).mpr (isNodPath_of_all_kind spec
      false (invol_pathToRealDPath_letters_ghost _)), fun hβ hα hforb ↦ hpair ?_⟩
  have h1 : (pathToRealDPath (β'.cons f)).letters.getLast hβ = unitArr f := by
    simp [pathToRealDPath]
  have hm : (pathToRealDPath (α'.cons e)).invol.letters =
      unitGhost e :: (pathToRealDPath α').invol.letters := by
    rw [invol_pathToRealDPath_cons, DPath.comp_letters, DPath.single_letters, List.singleton_append]
  have h2 : (pathToRealDPath (α'.cons e)).invol.letters.head hα = unitGhost e := by
    simp only [hm, List.head_cons]
  rwa [h1, h2] at hforb

/-- A monomial ending in distinct arrows `e ≠ f` has no forbidden pairs in `NodPath`. -/
theorem isNodPath_monomial_cons_ne (spec : ∀ u : V, IsRegularVertex u → Star u)
    {u v x₁ x₂ w : V} (α' : Path u x₁) (e : x₁ ⟶ w) (β' : Path v x₂) (f : x₂ ⟶ w)
    (hne : (⟨x₁, w, e⟩ : Quiver.Total V) ≠ ⟨x₂, w, f⟩) :
    IsNodPath spec (monomialDPath (α'.cons e) (β'.cons f)) :=
  isNodPath_monomial_cons_of spec α' e β' f fun hforb ↦ by
    rcases (isForbiddenPair_iff spec _ _).mp hforb with
      ⟨_, _, _, _, ha, hb⟩ | ⟨_, _, _, _, _, _, _, _, hbad, _⟩
    · cases ha; cases hb; exact hne rfl
    · cases hbad

/-- A monomial ending in a shared non-special arrow `e` has no forbidden pairs in `NodPath`. -/
theorem isNodPath_monomial_cons_ne_spec (spec : ∀ u : V, IsRegularVertex u → Star u)
    {u v x w : V} (α' : Path u x) (β' : Path v x) (e : x ⟶ w)
    (hne : ∀ hx : IsRegularVertex x, (⟨w, e⟩ : Star x) ≠ spec x hx) :
    IsNodPath spec (monomialDPath (α'.cons e) (β'.cons e)) :=
  isNodPath_monomial_cons_of spec α' e β' e fun hforb ↦ by
    rw [unitArr, unitGhost, isForbiddenPair_arrow_ghost_iff] at hforb; exact hne hforb.1 hforb.2.1

private lemma pathToRealDPath_injective {a b : V} :
    Function.Injective (pathToRealDPath : Path a b → DPath V (unitWeight V)) := fun p₁ p₂ h ↦
  Path.toTotalList_injective a b (List.map_injective_iff.mpr (by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ heq; cases heq; rfl) (congrArg DPath.letters h))

private lemma monomialDPath_injective {u v w : V} :
    Function.Injective (fun pq : Path u w × Path v w ↦ monomialDPath pq.1 pq.2) := by
  rintro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ h
  have hlet : (pathToRealDPath β₁).letters ++ (pathToRealDPath α₁).invol.letters =
      (pathToRealDPath β₂).letters ++ (pathToRealDPath α₂).invol.letters := congrArg DPath.letters h
  have htake : ∀ (ls₁ ls₂ : List (DLetter V (unitWeight V))),
      (∀ l ∈ ls₁, isArrowLetter l = true) → (∀ l ∈ ls₂, isArrowLetter l = false) →
      (ls₁ ++ ls₂).takeWhile isArrowLetter = ls₁ ∧
        (ls₁ ++ ls₂).dropWhile isArrowLetter = ls₂ := fun ls₁ ls₂ h₁ h₂ ↦ by
    induction ls₁ with
    | nil => cases ls₂ with | nil => simp | cons l _ => simp [h₂ l (List.mem_cons_self ..)]
    | cons l _ ih =>
      have ⟨ht, hd⟩ := ih (fun x hx ↦ h₁ x (List.mem_cons_of_mem _ hx))
      simp [h₁ l (List.mem_cons_self ..), ht, hd]
  have h1 := htake _ _ (pathToRealDPath_letters_arrow β₁) (invol_pathToRealDPath_letters_ghost α₁)
  have h2 := htake _ _ (pathToRealDPath_letters_arrow β₂) (invol_pathToRealDPath_letters_ghost α₂)
  have hβ : β₁ = β₂ := pathToRealDPath_injective (DPath.ext_of_src_letters rfl
    (h1.1.symm.trans ((congrArg (List.takeWhile isArrowLetter) hlet).trans h2.1)))
  have hα_inv : (pathToRealDPath α₁).invol = (pathToRealDPath α₂).invol :=
    DPath.ext_of_src_letters rfl
      (h1.2.symm.trans ((congrArg (List.dropWhile isArrowLetter) hlet).trans h2.2))
  exact Prod.ext (pathToRealDPath_injective (by simpa using congrArg DPath.invol hα_inv)) hβ

/-- Any injective family of reduced normal-form monomials is `k`-linearly independent. -/
theorem linearIndependent_monomials {k : Type w} [CommRing k] [Finite V] {ι : Type*}
    (spec : ∀ u : V, IsRegularVertex u → Star u) {u v w : V} (P : ι → Path u w) (Q : ι → Path v w)
    (hinj : Function.Injective (fun i ↦ (P i, Q i)))
    (hnod : ∀ i, IsNodPath spec (monomialDPath (P i) (Q i))) :
    LinearIndependent k (fun i : ι ↦ normalFormMonomial k (P i) (Q i)) := by
  let g : ι → NodPath V (unitWeight V) spec := fun i ↦ ⟨monomialDPath (P i) (Q i), hnod i⟩
  have hfun : (fun i : ι ↦ nodPathBasis k V spec (g i)) =
      fun i : ι ↦ normalFormMonomial k (P i) (Q i) := funext fun i ↦ by
    rw [nodPathBasis_apply, eval_monomialDPath]
  rw [← hfun]
  exact (nodPathBasis k V spec).linearIndependent.comp g
    fun _ _ h ↦ hinj (monomialDPath_injective (congrArg Subtype.val h))
end MonomialDPathEmbed

/-! ### 2. Generator subspace, length filtration, and exponential growth -/

section GeneratorAndFiltration
variable (k : Type w) [CommRing k] (V : Type u) [Quiver.{v} V] [Finite V]

/-- The `k`-subspace of `LeavittPathAlgebra k V` spanned by all vertex idempotents, real arrow
generators, and ghost arrow generators. -/
noncomputable def generatorSubspace : Submodule k (LeavittPathAlgebra k V) :=
  Submodule.span k (Set.range (vertex k (V := V)) ∪
    Set.range (fun e : Quiver.Total V ↦ arrow k e.hom) ∪
    Set.range (fun e : Quiver.Total V ↦ ghostArrow k e.hom))

/-- Definitional unfolding of `generatorSubspace`. -/
theorem generatorSubspace_def : generatorSubspace k V =
    Submodule.span k (Set.range (vertex k (V := V)) ∪
      Set.range (fun e : Quiver.Total V ↦ arrow k e.hom) ∪
      Set.range (fun e : Quiver.Total V ↦ ghostArrow k e.hom)) := by rfl

/-- The `n`-th step of the normal-form length filtration on `LeavittPathAlgebra k V`, spanned by
all `normalFormMonomial k α β` with `α.length + β.length ≤ n`. -/
noncomputable def normalFormFilt (n : ℕ) : Submodule k (LeavittPathAlgebra k V) :=
  Submodule.span k {x | ∃ (u v w : V) (α : Path u w) (β : Path v w),
    α.length + β.length ≤ n ∧ x = normalFormMonomial k α β}

/-- Definitional unfolding of `normalFormFilt`. -/
theorem normalFormFilt_def (n : ℕ) : normalFormFilt k V n =
    Submodule.span k {x | ∃ (u v w : V) (α : Path u w) (β : Path v w),
      α.length + β.length ≤ n ∧ x = normalFormMonomial k α β} := by rfl

variable {V}
/-- The identity `1` belongs to `generatorSubspace k V`. -/
theorem one_mem_generatorSubspace : (1 : LeavittPathAlgebra k V) ∈ generatorSubspace k V := by
  let _ := Fintype.ofFinite V
  rw [← (isUnitalCuntzKriegerFamily_universal k V).sum_vertex_eq_one, generatorSubspace_def]
  exact Submodule.sum_mem _ fun u _ ↦ Submodule.subset_span (Or.inl (Or.inl ⟨u, rfl⟩))

/-- Over a finite quiver `V`, `generatorSubspace k V` is finitely generated over `k`. -/
theorem finite_generatorSubspace [∀ a b : V, Finite (a ⟶ b)] :
    Module.Finite k (generatorSubspace k V) := by
  have _ : Finite (Quiver.Total V) :=
    Finite.of_injective (fun t : Quiver.Total V ↦ (⟨t.left, t.right, t.hom⟩ : Σ a b : V, a ⟶ b))
      fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
        obtain ⟨rfl, h1⟩ := Sigma.mk.inj h
        obtain ⟨rfl, h2⟩ := Sigma.mk.inj (eq_of_heq h1); obtain rfl := eq_of_heq h2; rfl
  exact Module.Finite.span_of_finite k
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _))

private lemma realPath_mem_gen_pow {u w : V} (α : Path u w) :
    realPath k α ∈ generatorSubspace k V ^ max 1 α.length := by
  rw [generatorSubspace_def]; induction α with
  | nil => rw [Path.length_nil, max_eq_left (Nat.zero_le 1), pow_one, realPath_nil]
           exact Submodule.subset_span (Or.inl (Or.inl ⟨u, rfl⟩))
  | cons α' e ih => cases α' with
    | nil => simp only [Path.length_cons, Path.length_nil, Nat.zero_add, max_self, pow_one,
               realPath_cons, realPath_nil, arrow_mul_vertex]
             exact Submodule.subset_span (Or.inl (Or.inr ⟨⟨_, _, e⟩, rfl⟩))
    | cons _ _ =>
      rw [Path.length_cons, max_eq_right (by simp), pow_succ', realPath_cons]
      rw [max_eq_right (by simp)] at ih
      exact Submodule.mul_mem_mul (Submodule.subset_span (Or.inl (Or.inr ⟨⟨_, _, e⟩, rfl⟩))) ih

private lemma ghostPath_mem_gen_pow {u w : V} (β : Path u w) :
    ghostPath k β ∈ generatorSubspace k V ^ max 1 β.length := by
  rw [generatorSubspace_def]; induction β with
  | nil => rw [Path.length_nil, max_eq_left (Nat.zero_le 1), pow_one, ghostPath_nil]
           exact Submodule.subset_span (Or.inl (Or.inl ⟨u, rfl⟩))
  | cons β' e ih => cases β' with
    | nil => simp only [Path.length_cons, Path.length_nil, Nat.zero_add, max_self, pow_one,
               ghostPath_cons, ghostPath_nil, vertex_mul_ghostArrow]
             exact Submodule.subset_span (Or.inr ⟨⟨_, _, e⟩, rfl⟩)
    | cons _ _ =>
      rw [Path.length_cons, max_eq_right (by simp), pow_succ, ghostPath_cons]
      rw [max_eq_right (by simp)] at ih
      exact Submodule.mul_mem_mul ih (Submodule.subset_span (Or.inr ⟨⟨_, _, e⟩, rfl⟩))

/-- `normalFormMonomial k α β` lies in `(generatorSubspace k V) ^ N` for
`N ≥ max 1 (α.length + β.length)`. -/
theorem normalFormMonomial_mem_gen_pow {u v w : V} (α : Path u w) (β : Path v w)
    {N : ℕ} (hN : max 1 (α.length + β.length) ≤ N) :
    normalFormMonomial k α β ∈ generatorSubspace k V ^ N := by
  refine pow_le_pow_right' (Submodule.one_le.mpr (one_mem_generatorSubspace k)) hN ?_
  rw [normalFormMonomial_def]; cases α with
  | nil => cases β with
    | nil => rw [ghostPath_nil, realPath_nil, vertex_mul_self, Path.length_nil, zero_add,
               max_eq_left (Nat.zero_le 1), pow_one, generatorSubspace_def]
             exact Submodule.subset_span (Or.inl (Or.inl ⟨u, rfl⟩))
    | cons β' f =>
      rw [realPath_nil, ghostPath_cons, mul_assoc, ghostArrow_mul_vertex, ← ghostPath_cons,
        Path.length_nil, zero_add]; exact ghostPath_mem_gen_pow k (β'.cons f)
  | cons α' e => cases β with
    | nil =>
      rw [ghostPath_nil, realPath_cons, ← mul_assoc, vertex_mul_arrow, ← realPath_cons,
        Path.length_nil, add_zero]; exact realPath_mem_gen_pow k (α'.cons e)
    | cons β' f =>
      have h1' := realPath_mem_gen_pow k (α'.cons e)
      have h2' := ghostPath_mem_gen_pow k (β'.cons f)
      rw [max_eq_right (by simp : 1 ≤ (α'.cons e).length)] at h1'
      rw [max_eq_right (by simp : 1 ≤ (β'.cons f).length)] at h2'
      rw [max_eq_right (by simp; omega), add_comm, pow_add]; exact Submodule.mul_mem_mul h2' h1'

/-- `normalFormFilt k V` forms a ring filtration of `LeavittPathAlgebra k V`. -/
theorem normalFormFilt_isRingFiltration :
    IsRingFiltration (normalFormFilt k V) (Algebra.Filtration.prev (normalFormFilt k V)) := by
  have hmono : Monotone (normalFormFilt k V) := fun _ _ hmn ↦ Submodule.span_mono <| by
    rintro _ ⟨u, v, w, α, β, hle, rfl⟩; exact ⟨u, v, w, α, β, hle.trans hmn, rfl⟩
  have h1 : (1 : LeavittPathAlgebra k V) ∈ normalFormFilt k V 0 := by
    let _ := Fintype.ofFinite V
    rw [← (isUnitalCuntzKriegerFamily_universal k V).sum_vertex_eq_one]
    exact Submodule.sum_mem _ fun u _ ↦ Submodule.subset_span ⟨u, u, u, .nil, .nil, by simp, by
      rw [normalFormMonomial_def, ghostPath_nil, realPath_nil, vertex_mul_self]⟩
  have hmul : ∀ {m n : ℕ} {x y : LeavittPathAlgebra k V},
      x ∈ normalFormFilt k V m → y ∈ normalFormFilt k V n → x * y ∈ normalFormFilt k V (m + n) := by
    intro m n x y hx hy; induction hx using Submodule.span_induction with
    | mem _ ha => induction hy using Submodule.span_induction with
      | mem _ hb =>
        rcases ha with ⟨u₁, v₁, w₁, α₁, β₁, h1, rfl⟩; rcases hb with ⟨u₂, v₂, w₂, α₂, β₂, h2, rfl⟩
        have hU := isCuntzKriegerFamily_universal k V
        have hassoc : normalFormMonomial k α₁ β₁ * normalFormMonomial k α₂ β₂ =
            ghostPath k β₁ * (realPath k α₁ * ghostPath k β₂) * realPath k α₂ := by
          simp only [normalFormMonomial_def, mul_assoc]
        classical
        by_cases huv : u₁ = v₂
        · subst huv; by_cases hp1 : TauCeti.Quiver.TotalPath.IsPrefix ⟨u₁, w₂, β₂⟩ ⟨u₁, w₁, α₁⟩
          · obtain ⟨γ, rfl⟩ := totalPath_isPrefix_mk_iff.mp hp1
            rw [hassoc, show realPath k (β₂.comp γ) * ghostPath k β₂ = realPath k γ by
              rw [realPath_def, ghostPath_def, hU.ckRealPath_comp_mul_ckGhostPath, ← realPath_def],
              mul_assoc, ← realPath_comp, ← normalFormMonomial_def]
            exact Submodule.subset_span ⟨_, _, _, α₂.comp γ, β₁, by
              rw [Path.length_comp] at h1 ⊢; omega, rfl⟩
          · by_cases hp2 : TauCeti.Quiver.TotalPath.IsPrefix ⟨u₁, w₁, α₁⟩ ⟨u₁, w₂, β₂⟩
            · obtain ⟨δ, rfl⟩ := totalPath_isPrefix_mk_iff.mp hp2
              rw [hassoc, show realPath k α₁ * ghostPath k (α₁.comp δ) = ghostPath k δ by
                rw [realPath_def, ghostPath_def, hU.ckRealPath_mul_ckGhostPath_comp,
                  ← ghostPath_def], ← ghostPath_comp, ← normalFormMonomial_def]
              exact Submodule.subset_span ⟨_, _, _, α₂, β₁.comp δ, by
                rw [Path.length_comp] at h2 ⊢; omega, rfl⟩
            · rw [hassoc, show realPath k α₁ * ghostPath k β₂ = 0 by
                rw [realPath_def, ghostPath_def,
                  hU.ckRealPath_mul_ckGhostPath_eq_zero_of_not_isPrefix α₁ β₂ hp2 hp1],
                mul_zero, zero_mul]; exact Submodule.zero_mem _
        · rw [hassoc, show realPath k α₁ * ghostPath k β₂ = 0 by
            rw [realPath_def, ghostPath_def, hU.ckRealPath_mul_ckGhostPath_of_source_ne α₁ β₂ huv],
            mul_zero, zero_mul]; exact Submodule.zero_mem _
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul r _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih
  have _ : SetLike.GradedMonoid (normalFormFilt k V) :=
    { one_mem := h1, mul_mem := fun {_ _ _ _} hx hy ↦ hmul hx hy }
  exact Algebra.Filtration.isRingFiltration hmono

/-- `normalFormFilt k V` is an exhaustive filtration of `LeavittPathAlgebra k V`. -/
theorem normalFormFilt_isExhaustive :
    Algebra.Filtration.IsExhaustive (normalFormFilt k V) := by
  refine ⟨top_unique ?_⟩; rw [← span_normalFormSet_eq_top k V, Submodule.span_le]
  intro x hx; obtain ⟨u, v, w, α, β, rfl⟩ := (mem_normalFormSet_iff k).mp hx
  exact Submodule.mem_iSup_of_mem (α.length + β.length)
    (Submodule.subset_span ⟨u, v, w, α, β, le_rfl, rfl⟩)

/-- Each filtration piece `normalFormFilt k V n` is finitely generated over `k`. -/
theorem normalFormFilt_finite [∀ a b : V, Finite (a ⟶ b)] (n : ℕ) :
    Module.Finite k (normalFormFilt k V n) := by
  have _ : Finite {q : TauCeti.Quiver.TotalPath V // q.2.2.length ≤ n} :=
    (TauCeti.Quiver.finite_setOf_length_le n).to_subtype
  let f : {p : {q : TauCeti.Quiver.TotalPath V // q.2.2.length ≤ n} ×
        {q : TauCeti.Quiver.TotalPath V // q.2.2.length ≤ n} // p.1.1.2.1 = p.2.1.2.1} →
      LeavittPathAlgebra k V := fun x ↦ normalFormMonomial k (x.2 ▸ x.1.1.1.2.2) x.1.2.1.2.2
  refine Module.Finite.span_of_finite k ((Set.finite_range f).subset ?_)
  rintro _ ⟨u, v, w, α, β, hle, rfl⟩
  exact ⟨⟨(⟨⟨u, w, α⟩, Nat.le_trans (Nat.le_add_right _ _) hle⟩,
    ⟨⟨v, w, β⟩, Nat.le_trans (Nat.le_add_left _ _) hle⟩), rfl⟩, rfl⟩
end GeneratorAndFiltration

end Quiver.LeavittPathAlgebra
