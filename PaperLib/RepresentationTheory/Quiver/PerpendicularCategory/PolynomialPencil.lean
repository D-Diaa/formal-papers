module

public import PaperLib.RepresentationTheory.Quiver.ExceptionalSequence.Basic

/-!
# Polynomial-Pencil Uniqueness of Rigid Indecomposable Quiver Representations

Over an infinite field `k` and a finite quiver `Q`, two rigid pointwise finite-dimensional
indecomposable representations `M, N : TauCeti.QuiverRep k Q` (`IsExceptional M`,
`IsExceptional N`) with the same dimension vector are isomorphic
(`nonempty_iso_of_isExceptional_of_dimVector_eq`).

## Proof architecture

1. **Fixed-carrier arrow families (`ArrowFamily`, `arrowToQuiverRep`)**:
   Using `Paths.lift` on `V := vertexSpace k Q M`, both `M` and any `N` with
   `dimVector M = dimVector N` are isomorphic to representations `arrowToQuiverRep x` and
   `arrowToQuiverRep y` whose vertex objects agree definitionally with `V`.
2. **Zariski-openness of surjectivity along affine-linear pencils
   (`exists_poly_ne_zero_of_surjective_pencil`)**:
   Given finite-dimensional `k`-vector spaces `U, W` and linear maps `A, B : U →ₗ[k] W` such that
   `A + t₁ • B` is surjective at some `t₁ : k`, choosing a right inverse `S : W →ₗ[k] U` produces a
   polynomial `P(T) := det_W (toMatrix ((A + T • B) ∘ S)) ∈ k[T]` with `P(t₁) = 1 ≠ 0` such that
   `P.eval t ≠ 0` implies `Function.Surjective (A + t • B)`.
3. **Rigid-companion isomorphism
   (`nonempty_iso_of_isExceptional_of_dimVector_eq_of_extZero_both`)**:
   Over *any* field `k` (finite or infinite), if `M` is `IsExceptional` and `Z` is pointwise
   finite-dimensional with `dimVector Z = dimVector M`, `ExtZero Z Z`, `ExtZero M Z`, and
   `ExtZero Z M`, decomposing `Z` by Krull–Schmidt and applying the Ringel–Euler formula and the
   Happel–Ringel lemma yields `Nonempty (M ≅ Z)`.
4. **Affine-line deformation (`nonempty_iso_of_isExceptional_of_dimVector_eq`)**:
   Along the affine pencil `L(s) := x + s • (y - x)` in `ArrowFamily k V`, all five differentials
   `homDifferential M_z M_z`, `homDifferential M_x M_z`, `homDifferential M_z M_x`,
   `homDifferential M_y M_z`, and `homDifferential M_z M_y` (`z = L(s)`) are affine-linear in `s`
   and surjective at `s = 0` or `s = 1`. Over `[Infinite k]`, the product of their five minor
   determinant polynomials is non-vanishing at some `t₀ : k`, giving `M ≅ M_{L(t₀)} ≅ N`.

## Main declarations

* `TauCeti.QuiverRep.exists_poly_ne_zero_of_surjective_pencil`: polynomial minor-determinant
  openness of surjectivity along an affine-linear family `A + t • B`.
* `TauCeti.QuiverRep.isIso_of_mono_of_dimVector_eq`: a monomorphism between `IsFinDim`
  representations of equal dimension vector is an isomorphism.
* `TauCeti.QuiverRep.nonempty_iso_of_isExceptional_of_dimVector_eq_of_extZero_both`: rigid
  companion isomorphism `M ≅ Z` from mutual `ExtZero` and self-rigidity of `Z`.
* `TauCeti.QuiverRep.nonempty_iso_of_isExceptional_of_dimVector_eq`: Crawley-Boevey / Kac /
  Schofield uniqueness of exceptional representations from their dimension vector over an infinite
  field.
* `TauCeti.QuiverRep.exists_isExceptional_pencil_witness_kronecker`: authentic `[Nontrivial]`
  witness over `ℚ` on `Quiver.Kronecker (Fin 2)`.

## Source correspondence

* D. Voigt, *Induzierte Darstellungen in der Theorie der endlichen, algebraischen Gruppen*,
  Lecture Notes in Math. **592** (1977).
* V. G. Kac, *Infinite root systems, representations of graphs and invariant theory*, Invent. Math.
  **56** (1980), 57–92, Proposition 1.
* A. Schofield, *Representations of rings over skew fields*, J. London Math. Soc. (2) **43** (1991).
* W. Crawley-Boevey, *Exceptional sequences of representations of quivers*, CMS Conf. Proc. **14**
  (1993), Lemma 1.
-/

public section

namespace TauCeti.QuiverRep

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped BigOperators Polynomial ZeroObject

universe u v w t

/-! ### 1. Affine Space of Arrow Maps on a Fixed Vertex-Module Family -/

section FixedCarrierRep

variable {k : Type u} {Q : Type v} [Field k] [Quiver.{w} Q]

private abbrev ArrowFamily (V : Q → Type t) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] :=
  ∀ i j : Q, (i ⟶ j) → (V i →ₗ[k] V j)

private def arrowToQuiverRep {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (x : ArrowFamily (k := k) V) : QuiverRep.{u, v, w, t} k Q :=
  Paths.lift
    { obj := fun i ↦ ModuleCat.of k (V i)
      map := fun {i j} a ↦ ModuleCat.ofHom (x i j a) }

private theorem mapₗ_arrowToQuiverRep {V : Q → Type t} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] (x : ArrowFamily (k := k) V) {i j : Q} (a : i ⟶ j) :
    mapₗ k Q (arrowToQuiverRep x) a.toPath = x i j a :=
  congrArg ModuleCat.Hom.hom
    (Paths.lift_toPath
      { obj := fun i ↦ ModuleCat.of k (V i)
        map := fun {i j} a ↦ ModuleCat.ofHom (x i j a) } a)

private theorem iso_self_arrowToQuiverRep (M : QuiverRep.{u, v, w, t} k Q) :
    ∃ x : ArrowFamily (k := k) (vertexSpace k Q M),
      Nonempty (M ≅ arrowToQuiverRep x) := by
  let x : ArrowFamily (k := k) (vertexSpace k Q M) := fun i j a ↦ mapₗ k Q M a.toPath
  refine ⟨x, ⟨Paths.liftNatIso (fun i ↦ (LinearEquiv.refl k (vertexSpace k Q M i)).toModuleIso)
    fun {i j} a ↦ ?_⟩⟩
  apply ModuleCat.hom_ext; ext v
  let v' : vertexSpace k Q M i := v
  have hmap : ((arrowToQuiverRep x).map a.toPath).hom = x i j a := mapₗ_arrowToQuiverRep x a
  change mapₗ k Q M a.toPath v' = ((arrowToQuiverRep x).map a.toPath).hom v'
  rw [hmap]
  rfl

private theorem exists_iso_arrowToQuiverRep_of_dimVector_eq
    {M N : QuiverRep.{u, v, w, t} k Q}
    (hM : IsFinDim k Q M) (hN : IsFinDim k Q N) (hdim : dimVector M = dimVector N) :
    ∃ y : ArrowFamily (k := k) (vertexSpace k Q M),
      Nonempty (N ≅ arrowToQuiverRep y) := by
  have _ : ∀ i : Q, FiniteDimensional k (vertexSpace k Q M i) := fun i ↦ isFinDim_iff.mp hM i
  have _ : ∀ i : Q, FiniteDimensional k (vertexSpace k Q N i) := fun i ↦ isFinDim_iff.mp hN i
  have hfr : ∀ i : Q, Module.finrank k (vertexSpace k Q N i) =
      Module.finrank k (vertexSpace k Q M i) := fun i ↦ by
    have hi := congrFun hdim i
    rw [dimVector_apply, dimVector_apply] at hi
    exact hi.symm
  let e (i : Q) : vertexSpace k Q N i ≃ₗ[k] vertexSpace k Q M i :=
    LinearEquiv.ofFinrankEq _ _ (hfr i)
  let y : ArrowFamily (k := k) (vertexSpace k Q M) := fun i j a ↦
    (e j).toLinearMap.comp ((mapₗ k Q N a.toPath).comp (e i).symm.toLinearMap)
  refine ⟨y, ⟨Paths.liftNatIso (fun i ↦ (e i).toModuleIso) fun {i j} a ↦ ?_⟩⟩
  apply ModuleCat.hom_ext; ext v
  let v' : vertexSpace k Q N i := v
  have hmap : ((arrowToQuiverRep y).map a.toPath).hom = y i j a := mapₗ_arrowToQuiverRep y a
  change (e j) (mapₗ k Q N a.toPath v') = ((arrowToQuiverRep y).map a.toPath).hom ((e i) v')
  rw [hmap]
  change (e j) (mapₗ k Q N a.toPath v') = (e j) (mapₗ k Q N a.toPath ((e i).symm ((e i) v')))
  rw [LinearEquiv.symm_apply_apply]

end FixedCarrierRep

/-! ### 2. Polynomial Openness of Surjectivity Along Affine Pencils -/

section PencilDeterminant

variable {k : Type u} [Field k]

/-- **Zariski-openness of linear surjectivity along an affine-linear pencil**: if `W` is a
finite-dimensional `k`-vector space and `A + t₁ • B : U →ₗ[k] W` is surjective at some `t₁ : k`,
then there exists a polynomial `P : k[X]` with `P.eval t₁ ≠ 0` (hence `P ≠ 0`) such that
`P.eval t ≠ 0` implies `Function.Surjective (A + t • B)` for every `t : k`. -/
theorem exists_poly_ne_zero_of_surjective_pencil
    {U W : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (A B : U →ₗ[k] W) (t₁ : k) (hsurj : Function.Surjective (A + t₁ • B)) :
    ∃ P : k[X], P.eval t₁ ≠ 0 ∧ ∀ t : k, P.eval t ≠ 0 → Function.Surjective (A + t • B) := by
  classical
  let m := Module.finrank k W
  let bW : Module.Basis (Fin m) k W := Module.finBasis k W
  have hsec : ∀ r : Fin m, ∃ u : U, (A + t₁ • B) u = bW r := fun r ↦ hsurj (bW r)
  choose u hu using hsec
  let S : W →ₗ[k] U := bW.constr k u
  have hS : ∀ r : Fin m, S (bW r) = u r := fun r ↦ bW.constr_basis k u r
  have hcomp_t₁ : (A + t₁ • B).comp S = LinearMap.id := by
    apply bW.ext; intro r
    rw [LinearMap.comp_apply, hS r, hu r, LinearMap.id_apply]
  let MA : Matrix (Fin m) (Fin m) k := LinearMap.toMatrix bW bW (A.comp S)
  let MB : Matrix (Fin m) (Fin m) k := LinearMap.toMatrix bW bW (B.comp S)
  let MP : Matrix (Fin m) (Fin m) k[X] :=
    MA.map Polynomial.C + (Polynomial.X : k[X]) • MB.map Polynomial.C
  let P : k[X] := MP.det
  have heval_mat : ∀ t : k,
      (Polynomial.evalRingHom t).mapMatrix MP = LinearMap.toMatrix bW bW ((A + t • B).comp S) := by
    intro t
    ext i j
    simp only [RingHom.mapMatrix_apply, MP, MA, MB, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, LinearMap.add_comp, LinearMap.smul_comp, map_add, map_smul,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul,
      Polynomial.eval_mul]
  have heval_det : ∀ t : k,
      P.eval t = (LinearMap.toMatrix bW bW ((A + t • B).comp S)).det := by
    intro t
    have hd := RingHom.map_det (Polynomial.evalRingHom t) MP
    rw [Polynomial.coe_evalRingHom, heval_mat t] at hd
    exact hd
  have hPt₁ : P.eval t₁ ≠ 0 := by
    rw [heval_det t₁, hcomp_t₁]
    have hid : (LinearMap.toMatrix bW bW (LinearMap.id : W →ₗ[k] W)).det = (1 : k) := by
      rw [LinearMap.toMatrix_id, Matrix.det_one]
    rw [hid]
    exact one_ne_zero
  refine ⟨P, hPt₁, fun t ht w ↦ ?_⟩
  rw [heval_det t] at ht
  let E : W →ₗ[k] W := (A + t • B).comp S
  have hunitM : IsUnit (LinearMap.toMatrix bW bW E) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit ht)
  obtain ⟨M_inv, hM_inv⟩ := hunitM
  let E_inv : W →ₗ[k] W := (LinearMap.toMatrix bW bW).symm ↑M_inv.inv
  have hEE : E.comp E_inv = LinearMap.id := by
    apply (LinearMap.toMatrix bW bW).injective
    rw [LinearMap.toMatrix_comp bW bW bW, LinearEquiv.apply_symm_apply, LinearMap.toMatrix_id,
      ← hM_inv]
    exact M_inv.val_inv
  exact ⟨S (E_inv w), LinearMap.congr_fun hEE w⟩

end PencilDeterminant

/-! ### 3. Rigid-Companion Isomorphism Over Arbitrary Fields -/

section RigidCompanion

variable {k : Type u} {Q : Type v} [Field k] [Quiver.{w} Q]

private theorem dimVector_biproduct_fin {s : ℕ}
    (Z : Fin s → QuiverRep.{u, v, w, t} k Q) (hZ : ∀ r, IsFinDim k Q (Z r)) (v : Q) :
    dimVector (⨁ Z) v = ∑ r : Fin s, dimVector (Z r) v := by
  induction s with
  | zero =>
    have h0 : IsZero (⨁ Z) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext' _ _ fun r ↦ Fin.elim0 r)
    have hzv : IsZero ((⨁ Z).obj ((Paths.of Q).obj v)) := (Functor.isZero_iff _).mp h0 _
    let _ : Subsingleton ((⨁ Z).obj ((Paths.of Q).obj v)) := ModuleCat.subsingleton_of_isZero hzv
    simp [dimVector_apply, Module.finrank_zero_of_subsingleton]
  | succ n ih =>
    let Z' : Fin n → QuiverRep.{u, v, w, t} k Q := fun r ↦ Z r.succ
    let e : (⨁ Z) ≅ Z 0 ⊞ (⨁ Z') :=
      { hom := biproduct.desc fun i ↦
          Fin.cases biprod.inl (fun j ↦ biproduct.ι Z' j ≫ biprod.inr) i
        inv := biprod.desc (biproduct.ι Z 0) (biproduct.desc fun j ↦ biproduct.ι Z j.succ)
        hom_inv_id := by
          apply biproduct.hom_ext'; intro i
          refine Fin.cases ?_ ?_ i
          · rw [Category.comp_id, ← Category.assoc, biproduct.ι_desc]
            exact biprod.inl_desc _ _
          · intro j
            rw [Category.comp_id, ← Category.assoc, biproduct.ι_desc]
            simp only [Fin.cases_succ, Category.assoc, biprod.inr_desc, biproduct.ι_desc]
        inv_hom_id := by
          apply biprod.hom_ext'
          · rw [Category.comp_id, ← Category.assoc, biprod.inl_desc, biproduct.ι_desc]; rfl
          · rw [Category.comp_id, ← Category.assoc, biprod.inr_desc]
            apply biproduct.hom_ext'; intro j
            rw [← Category.assoc, biproduct.ι_desc, biproduct.ι_desc]; rfl }
    have hZ'fd : IsFinDim k Q (⨁ Z') := isFinDim_biproduct Z' fun r ↦ hZ r.succ
    have hS : (ShortComplex.mk (biprod.inl : Z 0 ⟶ Z 0 ⊞ ⨁ Z') biprod.snd
        biprod.inl_snd).ShortExact :=
      (ShortComplex.Splitting.ofHasBinaryBiproduct (Z 0) (⨁ Z')).shortExact
    have hadd := congrFun (dimVector_add_of_shortExact hS
      (fun j ↦ isFinDim_iff.mp (hZ 0) j) (fun j ↦ isFinDim_iff.mp hZ'fd j)) v
    change dimVector (Z 0 ⊞ ⨁ Z') v = dimVector (Z 0) v + dimVector (⨁ Z') v at hadd
    rw [congrFun (dimVector_eq_of_iso e) v, hadd, ih Z' (fun r ↦ hZ r.succ), Fin.sum_univ_succ]

/-- A monomorphism between pointwise finite-dimensional representations with equal dimension
vectors is an isomorphism. -/
theorem isIso_of_mono_of_dimVector_eq {M N : QuiverRep.{u, v, w, t} k Q}
    (hM : IsFinDim k Q M) (hN : IsFinDim k Q N) (hdim : dimVector M = dimVector N)
    (f : M ⟶ N) [Mono f] : IsIso f := by
  refine (NatTrans.isIso_iff_isIso_app f).mpr fun v ↦ ?_
  change Q at v
  let _ : FiniteDimensional k (M.obj ((Paths.of Q).obj v)) := isFinDim_iff.mp hM v
  let _ : FiniteDimensional k (N.obj ((Paths.of Q).obj v)) := isFinDim_iff.mp hN v
  have hinj : Function.Injective (f.app ((Paths.of Q).obj v)).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hfr : Module.finrank k (M.obj ((Paths.of Q).obj v)) =
      Module.finrank k (N.obj ((Paths.of Q).obj v)) := by
    simpa only [dimVector_apply] using congrFun hdim v
  exact (ConcreteCategory.isIso_iff_bijective (f.app ((Paths.of Q).obj v))).mpr
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩

private lemma eulerForm_eq_finrank_hom_of_extZero [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    {A B : QuiverRep.{u, v, w, t} k Q} (hA : IsFinDim k Q A) (hB : IsFinDim k Q B)
    (hext : ExtZero A B) :
    eulerForm Q (fun v ↦ (dimVector A v : ℤ)) (fun v ↦ (dimVector B v : ℤ)) =
      Module.finrank k (A ⟶ B) := by
  have h1 := eulerForm_eq_finrank_hom_sub_finrank_ext hA hB
  have _ : Subsingleton (extSpace A B) := (extZero_iff_subsingleton A B).mp hext
  have hf0 : Module.finrank k (extSpace A B) = 0 := Module.finrank_zero_of_subsingleton
  rw [h1, hf0, Nat.cast_zero, sub_zero]

/-- **Rigid-companion isomorphism criterion**: over *any* field `k` and finite quiver `Q`, if `M` is
`IsExceptional` and `Z` is pointwise finite-dimensional with `dimVector Z = dimVector M`,
`ExtZero Z Z`, `ExtZero M Z`, and `ExtZero Z M`, then `Nonempty (M ≅ Z)`. -/
theorem nonempty_iso_of_isExceptional_of_dimVector_eq_of_extZero_both
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    {M Z : QuiverRep.{u, v, w, t} k Q}
    (hM : IsExceptional M) (hZfd : IsFinDim k Q Z)
    (hdim : dimVector Z = dimVector M)
    (hZZ : ExtZero Z Z) (hMZ : ExtZero M Z) (hZM : ExtZero Z M) :
    Nonempty (M ≅ Z) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  obtain ⟨s, P, hPind, hPfd, ⟨eZ⟩⟩ := exists_indecomposable_iso_biproduct Z hZfd
  have hidM : (𝟙 M : M ⟶ M) ≠ 0 := fun h0 ↦
    hM.not_isZero ((IsZero.iff_id_eq_zero M).mpr h0)
  have _ : FiniteDimensional k (M ⟶ M) := finiteDimensional_hom hM.isFinDim hM.isFinDim
  have _ : Nontrivial (M ⟶ M) := ⟨⟨𝟙 M, 0, hidM⟩⟩
  have hposMM : 0 < Module.finrank k (M ⟶ M) := Module.finrank_pos
  have heulMM := eulerForm_eq_finrank_hom_of_extZero hM.isFinDim hM.isFinDim hM.extZero
  have hfrMZ : Module.finrank k (M ⟶ Z) = Module.finrank k (M ⟶ M) := by
    have h1 := eulerForm_eq_finrank_hom_of_extZero hM.isFinDim hZfd hMZ
    rw [hdim, heulMM] at h1
    exact Int.ofNat.inj h1.symm
  have hMZ_ne : ∃ f : M ⟶ Z, f ≠ 0 := by
    have _ : FiniteDimensional k (M ⟶ Z) := finiteDimensional_hom hM.isFinDim hZfd
    have hpos : 0 < Module.finrank k (M ⟶ Z) := hfrMZ ▸ hposMM
    have _ : Nontrivial (M ⟶ Z) := Module.nontrivial_of_finrank_pos hpos
    exact exists_ne 0
  obtain ⟨f₀, hf₀⟩ := hMZ_ne
  have hex_j : ∃ j : Fin s, f₀ ≫ eZ.hom ≫ biproduct.π P j ≠ 0 := by
    by_contra! hall
    apply hf₀
    rw [← Category.comp_id f₀, ← eZ.hom_inv_id, ← Category.assoc]
    have hzero : f₀ ≫ eZ.hom = 0 := by
      apply biproduct.hom_ext; intro j
      rw [Limits.zero_comp]
      exact hall j
    rw [hzero, Limits.zero_comp]
  obtain ⟨j, hj⟩ := hex_j
  let g : M ⟶ P j := f₀ ≫ eZ.hom ≫ biproduct.π P j
  have hg_ne : g ≠ 0 := hj
  have hι_mono (r : Fin s) : Mono (biproduct.ι P r ≫ eZ.inv) := by
    have : SplitMono (biproduct.ι P r) := ⟨biproduct.π P r, biproduct.ι_π_self P r⟩
    exact mono_comp _ _
  have hπ_epi (r : Fin s) : Epi (eZ.hom ≫ biproduct.π P r) := by
    have : SplitEpi (biproduct.π P r) := ⟨biproduct.ι P r, biproduct.ι_π_self P r⟩
    exact epi_comp _ _
  have hPjM_ext : ExtZero (P j) M := hZM.of_mono_left (biproduct.ι P j ≫ eZ.inv)
  have hPjPr_ext (r : Fin s) : ExtZero (P j) (P r) :=
    (hZZ.of_mono_left (biproduct.ι P j ≫ eZ.inv)).of_epi_right (eZ.hom ≫ biproduct.π P r)
  have hdim_sum : (fun v ↦ (dimVector M v : ℤ)) =
      ∑ r : Fin s, fun v ↦ (dimVector (P r) v : ℤ) := by
    funext v
    rw [Finset.sum_apply, ← Nat.cast_sum, ← dimVector_biproduct_fin P hPfd v,
      ← congrFun (dimVector_eq_of_iso eZ) v, hdim]
  have heul_PjM : 0 < eulerForm Q (fun v ↦ (dimVector (P j) v : ℤ))
      (fun v ↦ (dimVector M v : ℤ)) := by
    rw [hdim_sum, map_sum]
    have hnonneg : ∀ r : Fin s,
        0 ≤ eulerForm Q (fun v ↦ (dimVector (P j) v : ℤ)) (fun v ↦ (dimVector (P r) v : ℤ)) := by
      intro r
      rw [eulerForm_eq_finrank_hom_of_extZero (hPfd j) (hPfd r) (hPjPr_ext r)]
      exact Nat.cast_nonneg _
    have hpos_jj : 0 < eulerForm Q (fun v ↦ (dimVector (P j) v : ℤ))
        (fun v ↦ (dimVector (P j) v : ℤ)) := by
      rw [eulerForm_eq_finrank_hom_of_extZero (hPfd j) (hPfd j) (hPjPr_ext j)]
      have hidPj : (𝟙 (P j) : P j ⟶ P j) ≠ 0 := fun h0 ↦
        (hPind j).1 ((IsZero.iff_id_eq_zero _).mpr h0)
      have _ : FiniteDimensional k (P j ⟶ P j) := finiteDimensional_hom (hPfd j) (hPfd j)
      have _ : Nontrivial (P j ⟶ P j) := ⟨⟨𝟙 (P j), 0, hidPj⟩⟩
      exact Nat.cast_pos.mpr Module.finrank_pos
    exact Finset.sum_pos' (fun r _ ↦ hnonneg r) ⟨j, Finset.mem_univ j, hpos_jj⟩
  have hPjM_ne : ∃ h : P j ⟶ M, h ≠ 0 := by
    have h1 := eulerForm_eq_finrank_hom_of_extZero (hPfd j) hM.isFinDim hPjM_ext
    have hpos : 0 < Module.finrank k (P j ⟶ M) := by omega
    have _ : FiniteDimensional k (P j ⟶ M) := finiteDimensional_hom (hPfd j) hM.isFinDim
    have _ : Nontrivial (P j ⟶ M) := Module.nontrivial_of_finrank_pos hpos
    exact exists_ne 0
  obtain ⟨h, hh_ne⟩ := hPjM_ne
  have hg_mono : Mono g := by
    rcases mono_or_epi_of_extZero hM.isFinDim (hPfd j) hM.indecomposable (hPind j)
        hPjM_ext hg_ne with hm | he
    · exact hm
    · have hgh_ne : g ≫ h ≠ 0 :=
        fun h0 ↦ hh_ne ((cancel_epi g).mp (h0.trans (Limits.comp_zero).symm))
      have : IsIso (g ≫ h) := hM.isIso_of_ne_zero hgh_ne
      exact mono_of_mono g h
  have hdim_le_M : ∀ v : Q, dimVector M v ≤ dimVector (P j) v := fun v ↦ by
    have hinj : Function.Injective (g.app ((Paths.of Q).obj v)).hom :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    let _ : FiniteDimensional k ((P j).obj ((Paths.of Q).obj v)) := isFinDim_iff.mp (hPfd j) v
    simpa only [dimVector_apply] using LinearMap.finrank_le_finrank_of_injective hinj
  have hdim_Pj_le_Z : ∀ v : Q, dimVector (P j) v ≤ dimVector Z v := fun v ↦ by
    have hinj : Function.Injective ((biproduct.ι P j ≫ eZ.inv).app ((Paths.of Q).obj v)).hom :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    let _ : FiniteDimensional k (Z.obj ((Paths.of Q).obj v)) := isFinDim_iff.mp hZfd v
    simpa only [dimVector_apply] using LinearMap.finrank_le_finrank_of_injective hinj
  have hdim_eq_Pj : dimVector M = dimVector (P j) := by
    funext v
    have h1 := hdim_le_M v
    have h2 := hdim_Pj_le_Z v
    rw [hdim] at h2
    omega
  have : IsIso g := isIso_of_mono_of_dimVector_eq hM.isFinDim (hPfd j) hdim_eq_Pj g
  have : IsIso (biproduct.ι P j ≫ eZ.inv) :=
    isIso_of_mono_of_dimVector_eq (hPfd j) hZfd (hdim_eq_Pj.symm.trans hdim.symm)
      (biproduct.ι P j ≫ eZ.inv)
  exact ⟨asIso g ≪≫ asIso (biproduct.ι P j ≫ eZ.inv)⟩

end RigidCompanion

/-! ### 4. Affine-Pencil Deformation Theorem Over Infinite Fields -/

section AffinePencilUniqueness

variable {k : Type u} {Q : Type v} [Field k] [Quiver.{w} Q]

/-- Concrete differential `(∀ i, V i →ₗ[k] V i) →ₗ[k] (∀ i j, (i ⟶ j) → (V i →ₗ[k] V j))` attached
to two arrow families `z₁, z₂ : ArrowFamily (k := k) V`. -/
private def rawDifferential {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (z₁ z₂ : ArrowFamily (k := k) V) :
    (∀ i : Q, V i →ₗ[k] V i) →ₗ[k] (∀ i j : Q, (i ⟶ j) → (V i →ₗ[k] V j)) where
  toFun f i j a := (z₂ i j a).comp (f i) - (f j).comp (z₁ i j a)
  map_add' f g := by
    funext i j a; apply LinearMap.ext; intro v
    simp only [Pi.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
      map_add]
    abel
  map_smul' c f := by
    funext i j a; apply LinearMap.ext; intro v
    simp only [Pi.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      map_smul, RingHom.id_apply, smul_sub]

private theorem surjective_homDifferential_iff_rawDifferential
    {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (z₁ z₂ : ArrowFamily (k := k) V) :
    Function.Surjective (homDifferential (arrowToQuiverRep z₁) (arrowToQuiverRep z₂)) ↔
      Function.Surjective (rawDifferential z₁ z₂) := by
  let R₁ := arrowToQuiverRep z₁
  let R₂ := arrowToQuiverRep z₂
  have heq : ∀ (f : HomVertex R₁ R₂) (i j : Q) (a : i ⟶ j) (v : V i),
      homDifferential R₁ R₂ f i j a v = rawDifferential z₁ z₂ f i j a v := by
    intro f i j a v
    have hd := LinearMap.congr_fun (homDifferential_apply (M := R₁) (N := R₂) f a) v
    rw [mapₗ_arrowToQuiverRep z₁ a, mapₗ_arrowToQuiverRep z₂ a] at hd
    exact hd
  constructor
  · intro hsurj g
    obtain ⟨f, hf⟩ := hsurj g
    refine ⟨f, ?_⟩
    funext i j a; apply LinearMap.ext; intro v
    exact (heq f i j a v).symm.trans (congrArg (fun h ↦ h i j a v) hf)
  · intro hsurj g
    obtain ⟨f, hf⟩ := hsurj g
    refine ⟨f, ?_⟩
    funext i j a; apply LinearMap.ext; intro v
    exact (heq f i j a v).trans (congrArg (fun h ↦ h i j a v) hf)

/-- **Crawley-Boevey / Kac / Schofield Rigidity Uniqueness**: over an infinite field `k` and a
finite quiver `Q`, any two exceptional representations `M, N : QuiverRep k Q` with equal dimension
vectors `dimVector M = dimVector N` are isomorphic (`Nonempty (M ≅ N)`). -/
theorem nonempty_iso_of_isExceptional_of_dimVector_eq
    [Infinite k] [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    {M N : QuiverRep.{u, v, w, t} k Q}
    (hM : IsExceptional M) (hN : IsExceptional N) (hdim : dimVector M = dimVector N) :
    Nonempty (M ≅ N) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  let V : Q → Type t := vertexSpace k Q M
  have hV_fd : ∀ i : Q, FiniteDimensional k (V i) := fun i ↦ isFinDim_iff.mp hM.isFinDim i
  obtain ⟨x, ⟨eMx⟩⟩ := iso_self_arrowToQuiverRep M
  obtain ⟨y, ⟨eNy⟩⟩ := exists_iso_arrowToQuiverRep_of_dimVector_eq hM.isFinDim hN.isFinDim hdim
  let Mx : QuiverRep.{u, v, w, t} k Q := arrowToQuiverRep x
  let My : QuiverRep.{u, v, w, t} k Q := arrowToQuiverRep y
  have hMx : IsExceptional Mx := hM.of_iso eMx
  have hMy : IsExceptional My := hN.of_iso eNy
  let L (s : k) : ArrowFamily (k := k) V := x + s • (y - x)
  have hL0 : L 0 = x := by simp [L]
  have hL1 : L 1 = y := by simp [L]
  have hMz_fd (s : k) : IsFinDim k Q (arrowToQuiverRep (L s)) :=
    isFinDim_iff.mpr fun i ↦ by
      change Q at i
      exact hV_fd i
  have hMz_dim (s : k) : dimVector (arrowToQuiverRep (L s)) = dimVector Mx := by
    funext i
    rw [dimVector_apply, dimVector_apply]
    rfl
  let A_zz := rawDifferential x x
  let B_zz := rawDifferential (y - x) (y - x)
  let B_xz := rawDifferential 0 (y - x)
  let B_zx := rawDifferential (y - x) 0
  let A_yz := rawDifferential y x
  let A_zy := rawDifferential x y
  have hpencil_zz (s : k) : A_zz + s • B_zz = rawDifferential (L s) (L s) := by
    apply LinearMap.ext; intro f; funext i j a; apply LinearMap.ext; intro v
    simp only [A_zz, B_zz, L, rawDifferential, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, map_add, map_sub, map_smul, smul_sub]
    abel
  have hpencil_xz (s : k) : A_zz + s • B_xz = rawDifferential x (L s) := by
    apply LinearMap.ext; intro f; funext i j a; apply LinearMap.ext; intro v
    simp only [A_zz, B_xz, L, rawDifferential, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
      LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.comp_apply, map_zero, sub_zero]
    abel
  have hpencil_zx (s : k) : A_zz + s • B_zx = rawDifferential (L s) x := by
    apply LinearMap.ext; intro f; funext i j a; apply LinearMap.ext; intro v
    simp only [A_zz, B_zx, L, rawDifferential, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
      LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.comp_apply,
      map_add, map_sub, map_smul, smul_sub, smul_zero]
    abel
  have hpencil_yz (s : k) : A_yz + s • B_xz = rawDifferential y (L s) := by
    apply LinearMap.ext; intro f; funext i j a; apply LinearMap.ext; intro v
    simp only [A_yz, B_xz, L, rawDifferential, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
      LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.comp_apply, map_zero, sub_zero]
    abel
  have hpencil_zy (s : k) : A_zy + s • B_zx = rawDifferential (L s) y := by
    apply LinearMap.ext; intro f; funext i j a; apply LinearMap.ext; intro v
    simp only [A_zy, B_zx, L, rawDifferential, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
      LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.comp_apply,
      map_add, map_sub, map_smul, smul_sub, smul_zero]
    abel
  have hsurj_zz : Function.Surjective (A_zz + (0 : k) • B_zz) := by
    rw [hpencil_zz 0, hL0, ← surjective_homDifferential_iff_rawDifferential]
    exact (extZero_iff Mx Mx).mp hMx.extZero
  have hsurj_xz : Function.Surjective (A_zz + (0 : k) • B_xz) := by
    rw [hpencil_xz 0, hL0, ← surjective_homDifferential_iff_rawDifferential]
    exact (extZero_iff Mx Mx).mp hMx.extZero
  have hsurj_zx : Function.Surjective (A_zz + (0 : k) • B_zx) := by
    rw [hpencil_zx 0, hL0, ← surjective_homDifferential_iff_rawDifferential]
    exact (extZero_iff Mx Mx).mp hMx.extZero
  have hsurj_yz : Function.Surjective (A_yz + (1 : k) • B_xz) := by
    rw [hpencil_yz 1, hL1, ← surjective_homDifferential_iff_rawDifferential]
    exact (extZero_iff My My).mp hMy.extZero
  have hsurj_zy : Function.Surjective (A_zy + (1 : k) • B_zx) := by
    rw [hpencil_zy 1, hL1, ← surjective_homDifferential_iff_rawDifferential]
    exact (extZero_iff My My).mp hMy.extZero
  obtain ⟨P₁, hP₁_0, hP₁⟩ := exists_poly_ne_zero_of_surjective_pencil A_zz B_zz 0 hsurj_zz
  obtain ⟨P₂, hP₂_0, hP₂⟩ := exists_poly_ne_zero_of_surjective_pencil A_zz B_xz 0 hsurj_xz
  obtain ⟨P₃, hP₃_0, hP₃⟩ := exists_poly_ne_zero_of_surjective_pencil A_zz B_zx 0 hsurj_zx
  obtain ⟨P₄, hP₄_1, hP₄⟩ := exists_poly_ne_zero_of_surjective_pencil A_yz B_xz 1 hsurj_yz
  obtain ⟨P₅, hP₅_1, hP₅⟩ := exists_poly_ne_zero_of_surjective_pencil A_zy B_zx 1 hsurj_zy
  have hP₁_ne : P₁ ≠ 0 := fun h0 ↦ hP₁_0 (by simp [h0])
  have hP₂_ne : P₂ ≠ 0 := fun h0 ↦ hP₂_0 (by simp [h0])
  have hP₃_ne : P₃ ≠ 0 := fun h0 ↦ hP₃_0 (by simp [h0])
  have hP₄_ne : P₄ ≠ 0 := fun h0 ↦ hP₄_1 (by simp [h0])
  have hP₅_ne : P₅ ≠ 0 := fun h0 ↦ hP₅_1 (by simp [h0])
  let P_all : k[X] := P₁ * P₂ * P₃ * P₄ * P₅
  have hP_all_ne : P_all ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP₁_ne hP₂_ne) hP₃_ne) hP₄_ne) hP₅_ne
  have hex_t₀ : ∃ t₀ : k, P_all.eval t₀ ≠ 0 := by
    by_contra! hall
    have hfin : (Set.univ : Set k).Finite := by
      refine P_all.roots.toFinset.finite_toSet.subset fun s _ ↦ ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_all_ne]
      exact hall s
    exact Set.infinite_univ hfin
  obtain ⟨t₀, ht₀⟩ := hex_t₀
  simp only [P_all, Polynomial.eval_mul, mul_ne_zero_iff] at ht₀
  rcases ht₀ with ⟨⟨⟨⟨ht₁, ht₂⟩, ht₃⟩, ht₄⟩, ht₅⟩
  let Mz := arrowToQuiverRep (L t₀)
  have hZZ : ExtZero Mz Mz := by
    rw [extZero_iff, surjective_homDifferential_iff_rawDifferential, ← hpencil_zz t₀]
    exact hP₁ t₀ ht₁
  have hXZ : ExtZero Mx Mz := by
    rw [extZero_iff, surjective_homDifferential_iff_rawDifferential, ← hpencil_xz t₀]
    exact hP₂ t₀ ht₂
  have hZX : ExtZero Mz Mx := by
    rw [extZero_iff, surjective_homDifferential_iff_rawDifferential, ← hpencil_zx t₀]
    exact hP₃ t₀ ht₃
  have hYZ : ExtZero My Mz := by
    rw [extZero_iff, surjective_homDifferential_iff_rawDifferential, ← hpencil_yz t₀]
    exact hP₄ t₀ ht₄
  have hZY : ExtZero Mz My := by
    rw [extZero_iff, surjective_homDifferential_iff_rawDifferential, ← hpencil_zy t₀]
    exact hP₅ t₀ ht₅
  have hdim_z_y : dimVector Mz = dimVector My := by
    funext i
    rw [dimVector_apply, dimVector_apply]
    rfl
  obtain ⟨eXz⟩ := nonempty_iso_of_isExceptional_of_dimVector_eq_of_extZero_both
    hMx (hMz_fd t₀) (hMz_dim t₀) hZZ hXZ hZX
  obtain ⟨eYz⟩ := nonempty_iso_of_isExceptional_of_dimVector_eq_of_extZero_both
    hMy (hMz_fd t₀) hdim_z_y hZZ hYZ hZY
  exact ⟨eMx ≪≫ eXz ≪≫ eYz.symm ≪≫ eNy.symm⟩

end AffinePencilUniqueness

/-! ### 5. Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Positive & negative non-vacuity witness**: on `Quiver.Kronecker (Fin 2)` over `ℚ` (an infinite
field that is *not* algebraically closed), `S_tgt := simpleRep ℚ (Quiver.Kronecker (Fin 2)) .tgt`
is nontrivial and exceptional, any exceptional representation with dimension vector
`dimVector S_tgt` is isomorphic to `S_tgt`, whereas the rigid non-indecomposable representation
`S_tgt ⊞ S_tgt` is not exceptional. -/
theorem exists_isExceptional_pencil_witness_kronecker :
    ∃ S : QuiverRep.{0, 0, 0, 0} ℚ (Quiver.Kronecker (Fin 2)),
      Nontrivial (S.obj ((Paths.of (Quiver.Kronecker (Fin 2))).obj .tgt)) ∧
      IsExceptional S ∧
      (∀ N : QuiverRep.{0, 0, 0, 0} ℚ (Quiver.Kronecker (Fin 2)),
        IsExceptional N → dimVector N = dimVector S → Nonempty (N ≅ S)) ∧
      ¬ IsExceptional (S ⊞ S) := by
  let S := simpleRep ℚ (Quiver.Kronecker (Fin 2)) .tgt
  have hnt : Nontrivial (S.obj ((Paths.of (Quiver.Kronecker (Fin 2))).obj .tgt)) :=
    ⟨⟨simpleRepGenerator ℚ (Q := Quiver.Kronecker (Fin 2)) .tgt, 0,
      simpleRepGenerator_ne_zero ℚ (Q := Quiver.Kronecker (Fin 2)) .tgt⟩⟩
  refine ⟨S, hnt, isExceptional_simpleRep_kronecker_tgt_rat,
    fun N hN hdim ↦ nonempty_iso_of_isExceptional_of_dimVector_eq hN
      isExceptional_simpleRep_kronecker_tgt_rat hdim,
    not_isExceptional_biprod_simpleRep_kronecker_tgt_rat⟩

end NonVacuityWitness

end TauCeti.QuiverRep
