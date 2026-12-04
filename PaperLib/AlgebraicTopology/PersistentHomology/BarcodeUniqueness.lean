module

public import PaperLib.AlgebraicTopology.PersistentHomology.PersistenceBarcode

/-!
# Persistence Basis Uniqueness and Intrinsic Block Functions

This module proves Krull–Schmidt barcode uniqueness for finite multiplicity-free interval
decompositions (`AlgebraicTopology.IntervalDecomp`) of a persistence module
$V : \mathbb{R} \to \mathrm{ModuleCat}\,K$, defines the intrinsic algebraic block function
`algebraicBlockFunction` of Gonzalez-Diaz, Soriano-Trigueros, and Torras-Casas (*Computational
Geometry* 112, 2023, Definition 3.1 & Section 6) via the submatrix on rows
$\mathbf{B}^-_I =
\{J \in \mathbf{B}(U) \mid a_I \in |J| \land J.\mathrm{right} \le I.\mathrm{right}\}$
and columns $\mathbf{A}^+_I$, proves its complete independence of persistence basis choices
(`IntervalDecomp`) and invariance under isomorphism of persistence morphisms, and proves its exact
agreement with `blockFunction` whenever no target interval with $a_J \le a_I$ fails to contain
$a_I$ (in particular when $a_I = 0$ and all target intervals satisfy $0 \le a_J$, or when every
target interval with $a_J \le a_I$ contains $a_I$).

## Main declarations

- `AlgebraicTopology.PersistenceInterval.upperOverlap`: the row-overlap subset
  $\mathbf{B}^-_I = \{J \in \mathbf{B} \mid a_I \in |J| \land
  J.\mathrm{right} \le I.\mathrm{right}\}$.
- `AlgebraicTopology.IntervalDecomp.barcode_eq_of_iso`,
  `AlgebraicTopology.IntervalDecomp.barcode_unique`: Krull–Schmidt uniqueness of `d.barcode`.
- `AlgebraicTopology.IntervalDecomp.restrictedSubmatrixAt`,
  `AlgebraicTopology.IntervalDecomp.algebraicBlockFunction`,
  `AlgebraicTopology.IntervalDecomp.algebraicBlockTargetSupport`: the intrinsic block function of
  Gonzalez-Diaz et al. and its target support.
- `AlgebraicTopology.IntervalDecomp.algebraicBlockFunction_indep_of_decomp`,
  `AlgebraicTopology.IntervalDecomp.algebraicBlockFunction_congr_iso`,
  `AlgebraicTopology.IntervalDecomp.algebraicBlockTargetSupport_congr_iso`: complete independence
  of `algebraicBlockFunction` from persistence basis choices and invariance under isomorphism of
  persistence morphisms.
- `AlgebraicTopology.IntervalDecomp.blockFunction_eq_algebraicBlockFunction_of_birth_mem`:
  exact agreement `blockFunction dV dU f I J = algebraicBlockFunction dV dU f I J` when every
  $J \in \mathbf{B}(U)$ with $a_J \le a_I$ satisfies $a_I \in |J|$.
-/

@[expose] public section

open CategoryTheory PaperLib.CategoryTheory

namespace AlgebraicTopology

namespace PersistenceInterval

/-- Row-overlap subset
$\mathbf{B}^-_I = \{J \in \mathbf{B} \mid a_I \in |J| \land J.\mathrm{right} \le I.\mathrm{right}\}$
of intervals in $\mathbf{B}$ admitting nonzero persistence morphisms from $I$. -/
noncomputable def upperOverlap (B : Finset PersistenceInterval) (I : PersistenceInterval) :
    Finset PersistenceInterval := by
  classical
  exact B.filter fun J ↦ I.birth ∈ J.toSet ∧ J.right ≤ I.right

/-- Membership characterization for `PersistenceInterval.upperOverlap`. -/
@[simp, grind =]
lemma mem_upperOverlap_iff {B : Finset PersistenceInterval} {I J : PersistenceInterval} :
    J ∈ upperOverlap B I ↔
      J ∈ B ∧ I.birth ∈ J.toSet ∧ J.right ≤ I.right := by
  classical
  simp [upperOverlap]

end PersistenceInterval

namespace IntervalDecomp

section BasisInvariance

variable {K : Type*} [Field K]

/-- Helper lemma: two strictly monotone functions `Fin n → PersistenceInterval` with the same range
are equal at every index. -/
private lemma eq_of_strictMono_range_eq {n : ℕ} {g₁ g₂ : Fin n → PersistenceInterval}
    (h₁ : StrictMono g₁) (h₂ : StrictMono g₂) (hrng : Set.range g₁ = Set.range g₂)
    (i : Fin n) : g₁ i = g₂ i := by
  suffices ∀ m : ℕ, ∀ (hm : m < n), g₁ ⟨m, hm⟩ = g₂ ⟨m, hm⟩ from this i.1 i.2
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have h1_in : g₁ ⟨m, hm⟩ ∈ Set.range g₂ := hrng ▸ ⟨⟨m, hm⟩, rfl⟩
    have h2_in : g₂ ⟨m, hm⟩ ∈ Set.range g₁ := hrng.symm ▸ ⟨⟨m, hm⟩, rfl⟩
    rcases h1_in with ⟨k₂, hk₂⟩
    rcases h2_in with ⟨k₁, hk₁⟩
    have hm_le_k₂ : m ≤ k₂.1 := by
      by_contra hlt
      have hlt' : k₂.1 < m := Nat.lt_of_not_ge hlt
      have heq := ih k₂.1 hlt' k₂.2
      exact ne_of_lt hlt' (congrArg Fin.val (h₁.injective (heq.trans hk₂)))
    have hm_le_k₁ : m ≤ k₁.1 := by
      by_contra hlt
      have hlt' : k₁.1 < m := Nat.lt_of_not_ge hlt
      have heq := ih k₁.1 hlt' k₁.2
      exact ne_of_lt hlt' (congrArg Fin.val (h₂.injective (heq.symm.trans hk₁)))
    exact le_antisymm (hk₁ ▸ h₁.monotone hm_le_k₁) (hk₂ ▸ h₂.monotone hm_le_k₂)

/-- Diagonal entries of an isomorphism `e : V ≅ V` with respect to `dV` are nonzero. -/
theorem matrixEntry_iso_diag_ne_zero {V : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (e : V ≅ V) (I : dV.barcode) :
    matrixEntry dV dV e.hom I I ≠ 0 := by
  classical
  have hcomp : matrixEntry dV dV (e.inv ≫ e.hom) I I = 1 := by
    rw [Iso.inv_hom_id, matrixEntry_id_eq]; simp
  rw [matrixEntry_comp_of_birth_mem dV dV dV e.inv e.hom I I I.1.birth_mem_toSet] at hcomp
  rw [Finset.sum_eq_single I] at hcomp
  · intro h0
    rw [h0, zero_mul] at hcomp
    exact zero_ne_one hcomp
  · intro L _ hLI
    by_cases h1 : matrixEntry dV dV e.hom I L = 0
    · simp [h1]
    · by_cases h2 : matrixEntry dV dV e.inv L I = 0
      · simp [h2]
      · obtain ⟨hb1, _, hd1⟩ := support_of_matrixEntry_ne_zero dV dV e.hom h1
        obtain ⟨hb2, _, hd2⟩ := support_of_matrixEntry_ne_zero dV dV e.inv h2
        exfalso
        exact hLI (Subtype.ext
          (PersistenceInterval.ext (le_antisymm hb2 hb1) (le_antisymm hd2 hd1)))
  · intro h; exact (h (Finset.mem_univ I)).elim

/-- Krull–Schmidt barcode uniqueness: if `e : V ≅ V'` is an isomorphism of persistence modules,
then any two multiplicity-free interval decompositions `dV` of `V` and `dV'` of `V'` have
identical barcodes `dV.barcode = dV'.barcode`. -/
theorem barcode_eq_of_iso {V V' : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dV' : IntervalDecomp V') (e : V ≅ V') :
    dV.barcode = dV'.barcode := by
  classical
  ext I
  constructor
  · intro hI
    let I_sub : dV.barcode := ⟨I, hI⟩
    have hcomp : matrixEntry dV dV (e.hom ≫ e.inv) I_sub I_sub = 1 := by
      rw [Iso.hom_inv_id, matrixEntry_id_eq]; simp
    rw [matrixEntry_comp_of_birth_mem dV dV' dV e.hom e.inv I_sub I_sub I.birth_mem_toSet] at hcomp
    have hex : ∃ J : dV'.barcode,
        matrixEntry dV' dV e.inv I_sub J * matrixEntry dV dV' e.hom J I_sub ≠ 0 := by
      by_contra hall
      push Not at hall
      rw [Finset.sum_eq_zero fun J _ ↦ hall J] at hcomp
      exact one_ne_zero hcomp.symm
    rcases hex with ⟨J, hnz⟩
    have h1 : matrixEntry dV' dV e.inv I_sub J ≠ 0 := left_ne_zero_of_mul hnz
    have h2 : matrixEntry dV dV' e.hom J I_sub ≠ 0 := right_ne_zero_of_mul hnz
    obtain ⟨hb1, _, hd1⟩ := support_of_matrixEntry_ne_zero dV' dV e.inv h1
    obtain ⟨hb2, _, hd2⟩ := support_of_matrixEntry_ne_zero dV dV' e.hom h2
    have hIJ : I = J.1 := PersistenceInterval.ext (le_antisymm hb1 hb2) (le_antisymm hd1 hd2)
    exact hIJ ▸ J.2
  · intro hI
    let I_sub : dV'.barcode := ⟨I, hI⟩
    have hcomp : matrixEntry dV' dV' (e.inv ≫ e.hom) I_sub I_sub = 1 := by
      rw [Iso.inv_hom_id, matrixEntry_id_eq]; simp
    rw [matrixEntry_comp_of_birth_mem dV' dV dV' e.inv e.hom I_sub I_sub I.birth_mem_toSet] at hcomp
    have hex : ∃ J : dV.barcode,
        matrixEntry dV dV' e.hom I_sub J * matrixEntry dV' dV e.inv J I_sub ≠ 0 := by
      by_contra hall
      push Not at hall
      rw [Finset.sum_eq_zero fun J _ ↦ hall J] at hcomp
      exact one_ne_zero hcomp.symm
    rcases hex with ⟨J, hnz⟩
    have h1 : matrixEntry dV dV' e.hom I_sub J ≠ 0 := left_ne_zero_of_mul hnz
    have h2 : matrixEntry dV' dV e.inv J I_sub ≠ 0 := right_ne_zero_of_mul hnz
    obtain ⟨hb1, _, hd1⟩ := support_of_matrixEntry_ne_zero dV dV' e.hom h1
    obtain ⟨hb2, _, hd2⟩ := support_of_matrixEntry_ne_zero dV' dV e.inv h2
    have hIJ : I = J.1 := PersistenceInterval.ext (le_antisymm hb1 hb2) (le_antisymm hd1 hd2)
    exact hIJ ▸ J.2

/-- Two interval decompositions of the same persistence module `V` have equal barcodes. -/
theorem barcode_unique {V : ℝ ⥤ ModuleCat K} (dV₁ dV₂ : IntervalDecomp V) :
    dV₁.barcode = dV₂.barcode :=
  barcode_eq_of_iso dV₁ dV₂ (Iso.refl V)

/-- Canonical automorphism `changeBasisIso d₁ d₂ : V ≅ V` sending `d₁`'s basis to `d₂`'s basis. -/
noncomputable def changeBasisIso {V : ℝ ⥤ ModuleCat K} (d₁ d₂ : IntervalDecomp V) : V ≅ V := by
  have hbar : d₁.barcode = d₂.barcode := barcode_unique d₁ d₂
  let to₂ : d₁.barcode → d₂.barcode := fun I ↦ ⟨I.1, (Finset.ext_iff.mp hbar I.1).mp I.2⟩
  let to₁ : d₂.barcode → d₁.barcode := fun J ↦ ⟨J.1, (Finset.ext_iff.mp hbar J.1).mpr J.2⟩
  let mid : ∀ t : ℝ, (∀ I : d₁.barcode, (intervalModule K I.1.toSet).obj t) ≃ₗ[K]
      (∀ J : d₂.barcode, (intervalModule K J.1.toSet).obj t) := fun t ↦
    { toFun := fun g J ↦ g (to₁ J)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun h I ↦ h (to₂ I)
      left_inv := fun g ↦ by funext I; rfl
      right_inv := fun h ↦ by funext J; rfl }
  let e_t : ∀ t : ℝ, V.obj t ≃ₗ[K] V.obj t := fun t ↦
    (d₁.equiv t).trans ((mid t).trans (d₂.equiv t).symm)
  refine NatIso.ofComponents (fun t ↦ (e_t t).toModuleIso) ?_
  intro s t f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  apply (d₂.equiv t).injective
  funext J
  have hL : d₂.equiv t (((e_t t).toModuleIso.hom).hom ((V.map f).hom v)) J =
      d₁.equiv t ((V.map f).hom v) (to₁ J) := by
    change d₂.equiv t ((d₂.equiv t).symm ((mid t) (d₁.equiv t ((V.map f).hom v)))) J = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hR : d₂.equiv t ((V.map f).hom (((e_t s).toModuleIso.hom).hom v)) J =
      (intervalModule K J.1.toSet).map (homOfLE f.le) (d₁.equiv s v (to₁ J)) := by
    have hf : V.map f = V.map (homOfLE f.le) := rfl
    rw [hf, d₂.map_equiv f.le]
    change (intervalModule K J.1.toSet).map (homOfLE f.le)
      (d₂.equiv s ((d₂.equiv s).symm ((mid s) (d₁.equiv s v))) J) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  change d₂.equiv t (((e_t t).toModuleIso.hom).hom ((V.map f).hom v)) J =
    d₂.equiv t ((V.map f).hom (((e_t s).toModuleIso.hom).hom v)) J
  rw [hL, hR]
  exact d₁.map_equiv f.le v (to₁ J)

/-- Expressing `matrixEntry dV₂ dU₂ f` via `changeBasisIso`. -/
theorem matrixEntry_changeBasisIso {V U : ℝ ⥤ ModuleCat K} (dV₁ dV₂ : IntervalDecomp V)
    (dU₁ dU₂ : IntervalDecomp U) (f : V ⟶ U)
    (J₁ : dU₁.barcode) (I₁ : dV₁.barcode) :
    let hU := barcode_unique dU₁ dU₂
    let hV := barcode_unique dV₁ dV₂
    matrixEntry dV₂ dU₂ f ⟨J₁.1, (Finset.ext_iff.mp hU J₁.1).mp J₁.2⟩
      ⟨I₁.1, (Finset.ext_iff.mp hV I₁.1).mp I₁.2⟩ =
      matrixEntry dV₁ dU₁ ((changeBasisIso dV₁ dV₂).hom ≫ f ≫ (changeBasisIso dU₁ dU₂).inv)
        J₁ I₁ := by
  classical
  intro hU hV
  set J₂ : dU₂.barcode := ⟨J₁.1, (Finset.ext_iff.mp hU J₁.1).mp J₁.2⟩
  set I₂ : dV₂.barcode := ⟨I₁.1, (Finset.ext_iff.mp hV I₁.1).mp I₁.2⟩
  have hbasisV : ∀ {t : ℝ} (ht : t ∈ I₁.1.toSet),
      (changeBasisIso dV₁ dV₂).hom.app t (dV₁.basisVec I₁ ht) = dV₂.basisVec I₂ ht := by
    intro t ht
    apply (dV₂.equiv t).injective
    funext L₂
    have h1 : dV₂.equiv t ((changeBasisIso dV₁ dV₂).hom.app t (dV₁.basisVec I₁ ht)) L₂ =
        dV₁.equiv t (dV₁.basisVec I₁ ht)
          ⟨L₂.1, (Finset.ext_iff.mp (barcode_unique dV₁ dV₂) L₂.1).mpr L₂.2⟩ := by
      simp only [changeBasisIso, NatIso.ofComponents_hom_app, LinearEquiv.toModuleIso_hom]
      change dV₂.equiv t ((dV₂.equiv t).symm _) L₂ = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [h1, dV₁.equiv_basisVec, dV₂.equiv_basisVec]
    by_cases hL : L₂ = I₂
    · subst hL
      have heq : (⟨I₂.1, (Finset.ext_iff.mp (barcode_unique dV₁ dV₂) I₂.1).mpr I₂.2⟩ :
          dV₁.barcode) = I₁ := Subtype.ext rfl
      rw [dite_eq_left heq, dite_eq_left rfl]
    · have hne : (⟨L₂.1, (Finset.ext_iff.mp (barcode_unique dV₁ dV₂) L₂.1).mpr L₂.2⟩ :
          dV₁.barcode) ≠ I₁ := fun h ↦ hL (Subtype.ext (congrArg (fun x : dV₁.barcode ↦ x.1) h))
      rw [dite_eq_right hne, dite_eq_right hL]
  have hcoordU : ∀ (t : ℝ) (u : U.obj t),
      dU₁.equiv t ((changeBasisIso dU₁ dU₂).inv.app t u) J₁ = dU₂.equiv t u J₂ := by
    intro t u
    simp only [changeBasisIso, NatIso.ofComponents_inv_app, LinearEquiv.toModuleIso_inv]
    change dU₁.equiv t ((dU₁.equiv t).symm _) J₁ = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [matrixEntry_def, matrixEntry_def]
  by_cases h : I₁.1.birth ∈ J₁.1.toSet
  · have h' : I₂.1.birth ∈ J₂.1.toSet := h
    rw [dite_eq_left h', dite_eq_left h]
    congr 1
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
    have hb : dV₂.basisVec I₂ I₂.1.birth_mem_toSet =
        (changeBasisIso dV₁ dV₂).hom.app I₁.1.birth (dV₁.basisVec I₁ I₁.1.birth_mem_toSet) :=
      (hbasisV I₁.1.birth_mem_toSet).symm
    rw [hb, ← hcoordU]
  · have h' : I₂.1.birth ∉ J₂.1.toSet := h
    rw [dite_eq_right h', dite_eq_right h]

/-! ### Intrinsic algebraic submatrix and block function (Gonzalez-Diaz et al. 2023) -/

/-- Row- and column-restricted submatrix $F_I^{\mathrm{alg}}$ of `associatedMatrix dV dU f` at
interval $I$: columns are indexed by $\mathrm{lowerCorner}\,d_V.\mathrm{barcode}\,I$, and rows
outside $\mathbf{B}^-_I = \{J \in \mathbf{B}(U) \mid a_I \in |J| \land
J.\mathrm{right} \le I.\mathrm{right}\}$ are zeroed out. -/
noncomputable def restrictedSubmatrixAt {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (I : PersistenceInterval) :
    Matrix (Fin dU.barcode.card) (Fin (PersistenceInterval.lowerCorner dV.barcode I).card) K :=
  let ordA := (PersistenceInterval.lowerCorner dV.barcode I).orderIsoOfFin rfl
  Matrix.of fun r c ↦ by
    classical
    exact if (dU.orderIsoFin r).1 ∈ PersistenceInterval.upperOverlap dU.barcode I then
      matrixEntry dV dU f (dU.orderIsoFin r)
        ⟨(ordA c).1, (PersistenceInterval.mem_lowerCorner_iff.mp (ordA c).2).1⟩
    else 0

/-- Intrinsic algebraic block function $\mathcal{M}_f^{\mathrm{alg}}(I, J)$ defined via column
reduction of `restrictedSubmatrixAt dV dU f I`. -/
noncomputable def algebraicBlockFunction {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (I J : PersistenceInterval) : ℕ := by
  classical
  exact if hI : I ∈ dV.barcode then
    if hJ : J ∈ dU.barcode then
      if (restrictedSubmatrixAt dV dU f I).columnReduce.columnPivot (lastColOfMem dV hI) =
          some (dU.orderIsoFin.symm ⟨J, hJ⟩) then 1 else 0
    else 0
  else 0

/-- Target support of `algebraicBlockFunction`. -/
noncomputable def algebraicBlockTargetSupport {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) : Finset PersistenceInterval := by
  classical
  exact dU.barcode.filter fun J ↦ ∃ I ∈ dV.barcode, algebraicBlockFunction dV dU f I J ≠ 0

/-- Membership characterization for `algebraicBlockTargetSupport`. -/
@[simp, grind =]
lemma mem_algebraicBlockTargetSupport_iff {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) {J : PersistenceInterval} :
    J ∈ algebraicBlockTargetSupport dV dU f ↔
      J ∈ dU.barcode ∧ ∃ I ∈ dV.barcode, algebraicBlockFunction dV dU f I J ≠ 0 := by
  classical
  simp [algebraicBlockTargetSupport]

/-- `algebraicBlockFunction` takes values in `{0, 1}`. -/
lemma algebraicBlockFunction_eq_zero_or_one {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (I J : PersistenceInterval) :
    algebraicBlockFunction dV dU f I J = 0 ∨ algebraicBlockFunction dV dU f I J = 1 := by
  classical
  unfold algebraicBlockFunction
  split_ifs <;> simp

/-- For any given `I`, at most one `J` satisfies `algebraicBlockFunction dV dU f I J = 1`. -/
theorem algebraicBlockFunction_unique_right {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) {I J₁ J₂ : PersistenceInterval}
    (h₁ : algebraicBlockFunction dV dU f I J₁ = 1)
    (h₂ : algebraicBlockFunction dV dU f I J₂ = 1) :
    J₁ = J₂ := by
  classical
  unfold algebraicBlockFunction at h₁ h₂
  by_cases hI : I ∈ dV.barcode
  · rw [dite_eq_left hI] at h₁ h₂
    by_cases hJ₁ : J₁ ∈ dU.barcode
    · rw [dite_eq_left hJ₁] at h₁
      by_cases hJ₂ : J₂ ∈ dU.barcode
      · rw [dite_eq_left hJ₂] at h₂
        by_cases hp₁ :
            (restrictedSubmatrixAt dV dU f I).columnReduce.columnPivot (lastColOfMem dV hI) =
              some (dU.orderIsoFin.symm ⟨J₁, hJ₁⟩)
        · by_cases hp₂ :
              (restrictedSubmatrixAt dV dU f I).columnReduce.columnPivot (lastColOfMem dV hI) =
                some (dU.orderIsoFin.symm ⟨J₂, hJ₂⟩)
          · rw [hp₁] at hp₂
            have hsym := Option.some.inj hp₂
            have hsub : (⟨J₁, hJ₁⟩ : dU.barcode) = ⟨J₂, hJ₂⟩ := dU.orderIsoFin.symm.injective hsym
            exact congrArg Subtype.val hsub
          · rw [ite_eq_right hp₂] at h₂; exact (zero_ne_one h₂).elim
        · rw [ite_eq_right hp₁] at h₁; exact (zero_ne_one h₁).elim
      · rw [dite_eq_right hJ₂] at h₂; exact (zero_ne_one h₂).elim
    · rw [dite_eq_right hJ₁] at h₁; exact (zero_ne_one h₁).elim
  · rw [dite_eq_right hI] at h₁; exact (zero_ne_one h₁).elim

/-- Exact matrix transformation formula on `restrictedSubmatrixAt` under domain and codomain
automorphisms `eV : V ≅ V` and `eU : U ≅ U`. -/
theorem restrictedSubmatrixAt_conj_aut {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (eV : V ≅ V) (eU : U ≅ U) (f : V ⟶ U) (I : PersistenceInterval) :
    ∃ (L : Matrix (Fin dU.barcode.card) (Fin dU.barcode.card) K)
      (R : Matrix (Fin (PersistenceInterval.lowerCorner dV.barcode I).card)
                  (Fin (PersistenceInterval.lowerCorner dV.barcode I).card) K),
      (∀ i, L i i ≠ 0) ∧ (∀ ⦃r c⦄, c < r → L r c = 0) ∧
      (∀ j, R j j ≠ 0) ∧ (∀ ⦃r c⦄, c < r → R r c = 0) ∧
      restrictedSubmatrixAt dV dU (eV.hom ≫ f ≫ eU.hom) I =
        L * restrictedSubmatrixAt dV dU f I * R := by
  classical
  let ordA := (PersistenceInterval.lowerCorner dV.barcode I).orderIsoOfFin rfl
  let toBarV : Fin (PersistenceInterval.lowerCorner dV.barcode I).card → dV.barcode :=
    fun c ↦ ⟨(ordA c).1, (PersistenceInterval.mem_lowerCorner_iff.mp (ordA c).2).1⟩
  let inB : Fin dU.barcode.card → Prop :=
    fun r ↦ (dU.orderIsoFin r).1 ∈ PersistenceInterval.upperOverlap dU.barcode I
  let L : Matrix (Fin dU.barcode.card) (Fin dU.barcode.card) K :=
    Matrix.of fun r s ↦
      if inB r then
        if inB s then matrixEntry dU dU eU.hom (dU.orderIsoFin r) (dU.orderIsoFin s) else 0
      else
        if r = s then 1 else 0
  let R : Matrix (Fin (PersistenceInterval.lowerCorner dV.barcode I).card)
      (Fin (PersistenceInterval.lowerCorner dV.barcode I).card) K :=
    Matrix.of fun r c ↦ matrixEntry dV dV eV.hom (toBarV r) (toBarV c)
  refine ⟨L, R, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [L, Matrix.of_apply]
    split_ifs with hi
    · exact matrixEntry_iso_diag_ne_zero dU eU (dU.orderIsoFin i)
    · exact one_ne_zero
  · intro r c hcr
    simp only [L, Matrix.of_apply]
    split_ifs with hr hc heq
    · exact matrixEntry_eq_zero_of_lt dU dU eU.hom (dU.strictMono_intervalAt hcr)
    · rfl
    · exact (ne_of_gt hcr heq).elim
    · rfl
  · intro j
    exact matrixEntry_iso_diag_ne_zero dV eV (toBarV j)
  · intro r c hcr
    have hlt : (toBarV c).1 < (toBarV r).1 := ordA.strictMono hcr
    exact matrixEntry_eq_zero_of_lt dV dV eV.hom hlt
  · ext r c
    simp only [restrictedSubmatrixAt, Matrix.of_apply, Matrix.mul_apply]
    have hL_apply : ∀ r' s', L r' s' =
        if inB r' then
          if inB s' then matrixEntry dU dU eU.hom (dU.orderIsoFin r') (dU.orderIsoFin s') else 0
        else if r' = s' then 1 else 0 := fun _ _ ↦ rfl
    by_cases hr : inB r
    · have hr' : (dU.orderIsoFin r).1 ∈ PersistenceInterval.upperOverlap dU.barcode I := hr
      rw [ite_eq_left hr']
      set J := dU.orderIsoFin r
      set C := toBarV c
      have hJ_ov := PersistenceInterval.mem_upperOverlap_iff.mp hr'
      have hC_lc := PersistenceInterval.mem_lowerCorner_iff.mp (ordA c).2
      by_cases hJC_birth : J.1.birth ≤ C.1.birth
      · have hCmemJ : C.1.birth ∈ J.1.toSet :=
          ⟨hJC_birth, RightBound.toPred_anti hC_lc.2.1 hJ_ov.2.1.2⟩
        have hcomp_assoc : eV.hom ≫ f ≫ eU.hom = (eV.hom ≫ f) ≫ eU.hom :=
          (Category.assoc _ _ _).symm
        change matrixEntry dV dU (eV.hom ≫ f ≫ eU.hom) J C = _
        rw [hcomp_assoc, matrixEntry_comp_of_birth_mem dV dU dU (eV.hom ≫ f) eU.hom J C hCmemJ,
          ← Equiv.sum_comp dU.orderIsoFin.toEquiv]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        set J' := dU.orderIsoFin s
        simp only [RelIso.coe_fn_toEquiv]
        by_cases hs : inB s
        · have hLs : L r s = matrixEntry dU dU eU.hom J J' := by
            rw [hL_apply, ite_eq_left hr, ite_eq_left hs]
          rw [hLs]
          have hJ'_ov := PersistenceInterval.mem_upperOverlap_iff.mp hs
          by_cases hJ'C : J'.1.birth ≤ C.1.birth
          · have hCmemJ' : C.1.birth ∈ J'.1.toSet :=
              ⟨hJ'C, RightBound.toPred_anti hC_lc.2.1 hJ'_ov.2.1.2⟩
            rw [matrixEntry_comp_of_birth_mem dV dV dU eV.hom f J' C hCmemJ']
            have hsum_lc : (∑ L_int : dV.barcode,
                matrixEntry dV dU f J' L_int * matrixEntry dV dV eV.hom L_int C) =
                ∑ k : Fin (PersistenceInterval.lowerCorner dV.barcode I).card,
                  matrixEntry dV dU f J' (toBarV k) * R k c := by
              have hinj : Function.Injective toBarV := fun a b hab ↦
                ordA.injective (Subtype.ext (congrArg (fun x : dV.barcode ↦ x.1) hab))
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image toBarV)),
                Finset.sum_image (fun a _ b _ h ↦ hinj h)]
              · rfl
              · intro L_int _ hnot
                by_cases he0 : matrixEntry dV dV eV.hom L_int C = 0
                · simp [he0]
                · obtain ⟨hbL, _, hdL⟩ := support_of_matrixEntry_ne_zero dV dV eV.hom he0
                  have hmemLC : L_int.1 ∈ PersistenceInterval.lowerCorner dV.barcode I :=
                    PersistenceInterval.mem_lowerCorner_iff.mpr
                      ⟨L_int.2, hbL.trans hC_lc.2.1, hdL.trans hC_lc.2.2⟩
                  exfalso
                  refine hnot (Finset.mem_image.mpr ⟨ordA.symm ⟨L_int.1, hmemLC⟩,
                    Finset.mem_univ _, ?_⟩)
                  apply Subtype.ext
                  simp [toBarV, ordA]
            rw [hsum_lc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hss : (dU.orderIsoFin s).1 ∈ PersistenceInterval.upperOverlap dU.barcode I := hs
            rw [ite_eq_left hss]
            ring
          · have hnotJ' : C.1.birth ∉ J'.1.toSet := fun hm ↦ hJ'C hm.1
            have hLHS0 : matrixEntry dV dU (eV.hom ≫ f) J' C = 0 :=
              matrixEntry_eq_zero_of_notMem dV dU (eV.hom ≫ f) hnotJ'
            rw [hLHS0, mul_zero]
            symm
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            by_cases hek : R k c = 0
            · simp [hek]
            · obtain ⟨hb_k, _, _⟩ := support_of_matrixEntry_ne_zero dV dV eV.hom hek
              have hfk0 : matrixEntry dV dU f J' (toBarV k) = 0 := by
                by_contra hfnz
                obtain ⟨hb_f, _, _⟩ := support_of_matrixEntry_ne_zero dV dU f hfnz
                exact hJ'C (hb_f.trans hb_k)
              have hss : (dU.orderIsoFin s).1 ∈ PersistenceInterval.upperOverlap dU.barcode I := hs
              rw [ite_eq_left hss, hfk0]
              ring
        · have hLs0 : L r s = 0 := by rw [hL_apply, ite_eq_left hr, ite_eq_right hs]
          have hRHS0 : ∑ x, L r s *
              (if (dU.orderIsoFin s).1 ∈ PersistenceInterval.upperOverlap dU.barcode I then
                dV.matrixEntry dU f (dU.orderIsoFin s) (toBarV x) else 0) * R x c = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by rw [hLs0, zero_mul, zero_mul]
          rw [hRHS0]
          change matrixEntry dU dU eU.hom J J' * matrixEntry dV dU (eV.hom ≫ f) J' C = 0
          by_cases heU0 : matrixEntry dU dU eU.hom J J' = 0
          · rw [heU0, zero_mul]
          · by_cases hf0 : matrixEntry dV dU (eV.hom ≫ f) J' C = 0
            · rw [hf0, mul_zero]
            · obtain ⟨_, _, hd1⟩ := support_of_matrixEntry_ne_zero dU dU eU.hom heU0
              obtain ⟨hb2, _, hd2⟩ := support_of_matrixEntry_ne_zero dV dU (eV.hom ≫ f) hf0
              exfalso
              exact hs (PersistenceInterval.mem_upperOverlap_iff.mpr
                ⟨J'.2, ⟨hb2.trans hC_lc.2.1, RightBound.le_iff_forall_imp.mp hd1 I.birth
                  hJ_ov.2.1.2⟩, hd2.trans hC_lc.2.2⟩)
      · have hnotJ : C.1.birth ∉ J.1.toSet := fun hm ↦ hJC_birth hm.1
        have hLHS0 : matrixEntry dV dU (eV.hom ≫ f ≫ eU.hom) J C = 0 :=
          matrixEntry_eq_zero_of_notMem dV dU (eV.hom ≫ f ≫ eU.hom) hnotJ
        rw [hLHS0]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hek : R k c = 0
        · simp [hek]
        · obtain ⟨hb_k, _, _⟩ := support_of_matrixEntry_ne_zero dV dV eV.hom hek
          have hsum0 : ∑ s : Fin dU.barcode.card, L r s *
              (if (dU.orderIsoFin s).1 ∈ PersistenceInterval.upperOverlap dU.barcode I then
                dV.matrixEntry dU f (dU.orderIsoFin s) (toBarV k) else 0) = 0 := by
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            by_cases hs : inB s
            · have hLs_eq : L r s = matrixEntry dU dU eU.hom J (dU.orderIsoFin s) := by
                rw [hL_apply, ite_eq_left hr, ite_eq_left hs]
              by_cases heU0 : matrixEntry dU dU eU.hom J (dU.orderIsoFin s) = 0
              · rw [hLs_eq, heU0, zero_mul]
              · obtain ⟨hb_eU, _, _⟩ := support_of_matrixEntry_ne_zero dU dU eU.hom heU0
                have hfk0 : matrixEntry dV dU f (dU.orderIsoFin s) (toBarV k) = 0 := by
                  by_contra hfnz
                  obtain ⟨hb_f, _, _⟩ := support_of_matrixEntry_ne_zero dV dU f hfnz
                  exact hJC_birth (hb_eU.trans (hb_f.trans hb_k))
                have hss : (dU.orderIsoFin s).1 ∈
                    PersistenceInterval.upperOverlap dU.barcode I := hs
                rw [ite_eq_left hss, hfk0, mul_zero]
            · have hLs0 : L r s = 0 := by rw [hL_apply, ite_eq_left hr, ite_eq_right hs]
              rw [hLs0, zero_mul]
          rw [hsum0, zero_mul]
    · have hr' : (dU.orderIsoFin r).1 ∉ PersistenceInterval.upperOverlap dU.barcode I := hr
      rw [ite_eq_right hr']
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hsum0 : ∑ s : Fin dU.barcode.card, L r s *
          (if (dU.orderIsoFin s).1 ∈ PersistenceInterval.upperOverlap dU.barcode I then
            dV.matrixEntry dU f (dU.orderIsoFin s) (toBarV k) else 0) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        by_cases hrs : r = s
        · subst hrs
          rw [hL_apply, ite_eq_right hr, ite_eq_left rfl, ite_eq_right hr', mul_zero]
        · rw [hL_apply, ite_eq_right hr, ite_eq_right hrs, zero_mul]
      rw [hsum0, zero_mul]

/-- Pre- and post-composing `f` with automorphisms `eV : V ≅ V` and `eU : U ≅ U` leaves
`algebraicBlockFunction` unchanged. -/
theorem algebraicBlockFunction_conj_aut {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (eV : V ≅ V) (eU : U ≅ U) (f : V ⟶ U)
    (I J : PersistenceInterval) :
    algebraicBlockFunction dV dU (eV.hom ≫ f ≫ eU.hom) I J =
      algebraicBlockFunction dV dU f I J := by
  classical
  obtain ⟨L, R, hLd, hLl, hRd, hRl, hmat⟩ := restrictedSubmatrixAt_conj_aut dV dU eV eU f I
  unfold algebraicBlockFunction
  by_cases hI : I ∈ dV.barcode
  · rw [dite_eq_left hI, dite_eq_left hI]
    by_cases hJ : J ∈ dU.barcode
    · rw [dite_eq_left hJ, dite_eq_left hJ]
      have hpiv : (restrictedSubmatrixAt dV dU (eV.hom ≫ f ≫ eU.hom) I).columnReduce.columnPivot
          (lastColOfMem dV hI) =
          (restrictedSubmatrixAt dV dU f I).columnReduce.columnPivot (lastColOfMem dV hI) := by
        rw [hmat, Matrix.columnPivot_columnReduce_mul_upper _ hRd hRl,
          Matrix.columnPivot_columnReduce_mul_left_upper hLd hLl]
      rw [hpiv]
    · rw [dite_eq_right hJ, dite_eq_right hJ]
  · rw [dite_eq_right hI, dite_eq_right hI]

/-- Complete independence of `algebraicBlockFunction` from the choice of persistence decompositions
`dV₁, dV₂` of `V` and `dU₁, dU₂` of `U`. -/
theorem algebraicBlockFunction_indep_of_decomp {V U : ℝ ⥤ ModuleCat K}
    (dV₁ dV₂ : IntervalDecomp V) (dU₁ dU₂ : IntervalDecomp U) (f : V ⟶ U)
    (I J : PersistenceInterval) :
    algebraicBlockFunction dV₂ dU₂ f I J = algebraicBlockFunction dV₁ dU₁ f I J := by
  classical
  have hbarV : dV₁.barcode = dV₂.barcode := barcode_unique dV₁ dV₂
  have hbarU : dU₁.barcode = dU₂.barcode := barcode_unique dU₁ dU₂
  set f' := (changeBasisIso dV₁ dV₂).hom ≫ f ≫ (changeBasisIso dU₁ dU₂).inv
  suffices h : algebraicBlockFunction dV₂ dU₂ f I J = algebraicBlockFunction dV₁ dU₁ f' I J by
    rw [h]
    exact algebraicBlockFunction_conj_aut dV₁ dU₁ (changeBasisIso dV₁ dV₂)
      (changeBasisIso dU₁ dU₂).symm f I J
  unfold algebraicBlockFunction
  by_cases hI₁ : I ∈ dV₁.barcode
  · have hI₂ : I ∈ dV₂.barcode := (Finset.ext_iff.mp hbarV I).mp hI₁
    rw [dite_eq_left hI₂, dite_eq_left hI₁]
    by_cases hJ₁ : J ∈ dU₁.barcode
    · have hJ₂ : J ∈ dU₂.barcode := (Finset.ext_iff.mp hbarU J).mp hJ₁
      rw [dite_eq_left hJ₂, dite_eq_left hJ₁]
      have hcardU : dU₂.barcode.card = dU₁.barcode.card := congrArg Finset.card hbarU.symm
      have hLC_eq : PersistenceInterval.lowerCorner dV₂.barcode I =
          PersistenceInterval.lowerCorner dV₁.barcode I := by rw [hbarV]
      have hcardLC : (PersistenceInterval.lowerCorner dV₂.barcode I).card =
          (PersistenceInterval.lowerCorner dV₁.barcode I).card := congrArg Finset.card hLC_eq
      have hU_ord : ∀ r : Fin dU₂.barcode.card,
          (dU₂.orderIsoFin r).1 = (dU₁.orderIsoFin (Fin.cast hcardU r)).1 := by
        intro r
        refine eq_of_strictMono_range_eq dU₂.strictMono_intervalAt
          (fun _ _ h ↦ dU₁.strictMono_intervalAt h) ?_ r
        ext x
        simp only [Set.mem_range, intervalAt_def]
        constructor
        · rintro ⟨k, rfl⟩
          have hx1 : (dU₂.orderIsoFin k).1 ∈ dU₁.barcode :=
            (Finset.ext_iff.mp hbarU _).mpr (dU₂.orderIsoFin k).2
          refine ⟨Fin.cast hcardU.symm (dU₁.orderIsoFin.symm ⟨_, hx1⟩), ?_⟩
          simp
        · rintro ⟨k, rfl⟩
          have hx2 : (dU₁.orderIsoFin (Fin.cast hcardU k)).1 ∈ dU₂.barcode :=
            (Finset.ext_iff.mp hbarU _).mp (dU₁.orderIsoFin (Fin.cast hcardU k)).2
          refine ⟨dU₂.orderIsoFin.symm ⟨_, hx2⟩, ?_⟩
          simp
      have hV_ord : ∀ c : Fin (PersistenceInterval.lowerCorner dV₂.barcode I).card,
          (((PersistenceInterval.lowerCorner dV₂.barcode I).orderIsoOfFin rfl) c).1 =
            (((PersistenceInterval.lowerCorner dV₁.barcode I).orderIsoOfFin rfl)
              (Fin.cast hcardLC c)).1 := by
        intro c
        let S₂ := PersistenceInterval.lowerCorner dV₂.barcode I
        let S₁ := PersistenceInterval.lowerCorner dV₁.barcode I
        let g₁ : Fin S₂.card → PersistenceInterval := fun k ↦ ((S₂.orderIsoOfFin rfl) k).1
        let g₂ : Fin S₂.card → PersistenceInterval :=
          fun k ↦ ((S₁.orderIsoOfFin rfl) (Fin.cast hcardLC k)).1
        have hg₁ : StrictMono g₁ := fun _ _ h ↦ (S₂.orderIsoOfFin rfl).strictMono h
        have hg₂ : StrictMono g₂ := fun _ _ h ↦ (S₁.orderIsoOfFin rfl).strictMono h
        refine eq_of_strictMono_range_eq hg₁ hg₂ ?_ c
        ext x
        simp only [Set.mem_range, g₁, g₂]
        constructor
        · rintro ⟨k, rfl⟩
          have hx1 : ((S₂.orderIsoOfFin rfl) k).1 ∈ S₁ :=
            (Finset.ext_iff.mp hLC_eq _).mp ((S₂.orderIsoOfFin rfl) k).2
          refine ⟨Fin.cast hcardLC.symm ((S₁.orderIsoOfFin rfl).symm ⟨_, hx1⟩), ?_⟩
          simp
        · rintro ⟨k, rfl⟩
          have hx2 : ((S₁.orderIsoOfFin rfl) (Fin.cast hcardLC k)).1 ∈ S₂ :=
            (Finset.ext_iff.mp hLC_eq _).mpr ((S₁.orderIsoOfFin rfl) (Fin.cast hcardLC k)).2
          refine ⟨(S₂.orderIsoOfFin rfl).symm ⟨_, hx2⟩, ?_⟩
          simp
      have hsub_cast : restrictedSubmatrixAt dV₂ dU₂ f I =
          (restrictedSubmatrixAt dV₁ dU₁ f' I).submatrix
            (Fin.cast hcardU) (Fin.cast hcardLC) := by
        ext r c
        simp only [restrictedSubmatrixAt, Matrix.of_apply, Matrix.submatrix_apply]
        have hov_iff : (dU₂.orderIsoFin r).1 ∈ PersistenceInterval.upperOverlap dU₂.barcode I ↔
            (dU₁.orderIsoFin (Fin.cast hcardU r)).1 ∈
              PersistenceInterval.upperOverlap dU₁.barcode I := by
          simp only [PersistenceInterval.mem_upperOverlap_iff, hU_ord r, Finset.ext_iff.mp hbarU]
        by_cases hov : (dU₁.orderIsoFin (Fin.cast hcardU r)).1 ∈
            PersistenceInterval.upperOverlap dU₁.barcode I
        · rw [ite_eq_left (hov_iff.mpr hov), ite_eq_left hov]
          have hm := matrixEntry_changeBasisIso dV₁ dV₂ dU₁ dU₂ f
            (dU₁.orderIsoFin (Fin.cast hcardU r))
            ⟨(((PersistenceInterval.lowerCorner dV₁.barcode I).orderIsoOfFin rfl)
              (Fin.cast hcardLC c)).1,
              (PersistenceInterval.mem_lowerCorner_iff.mp
                (((PersistenceInterval.lowerCorner dV₁.barcode I).orderIsoOfFin rfl)
                  (Fin.cast hcardLC c)).2).1⟩
          convert hm using 2
          · exact Subtype.ext (hU_ord r)
          · exact Subtype.ext (hV_ord c)
        · rw [ite_eq_right (mt hov_iff.mp hov), ite_eq_right hov]
      have hpiv_cast : ∀ {m₁ m₂ n₁ n₂ : ℕ} (hm : m₂ = m₁) (hn : n₂ = n₁)
          (A : Matrix (Fin m₁) (Fin n₁) K) (j : Fin n₂),
          (A.submatrix (Fin.cast hm) (Fin.cast hn)).columnReduce.columnPivot j =
            (A.columnReduce.columnPivot (Fin.cast hn j)).map (Fin.cast hm.symm) := by
        rintro m₁ m₂ n₁ n₂ rfl rfl A j
        simp
      rw [hsub_cast, hpiv_cast hcardU hcardLC]
      have hlast_cast : Fin.cast hcardLC (lastColOfMem dV₂ hI₂) = lastColOfMem dV₁ hI₁ := by
        ext; simp [hcardLC]
      rw [hlast_cast]
      have hr_cast : Fin.cast hcardU.symm (dU₁.orderIsoFin.symm ⟨J, hJ₁⟩) =
          dU₂.orderIsoFin.symm ⟨J, hJ₂⟩ := by
        apply dU₂.intervalAt_injective
        simp only [intervalAt_def]
        rw [hU_ord]
        simp
      rw [← hr_cast]
      cases (restrictedSubmatrixAt dV₁ dU₁ f' I).columnReduce.columnPivot
          (lastColOfMem dV₁ hI₁) with
      | none => simp
      | some r₀ =>
        simp only [Option.map_some, Option.some.injEq]
        have hinj : Function.Injective (Fin.cast hcardU.symm) :=
          (Fin.castOrderIso hcardU.symm).injective
        simp [hinj.eq_iff]
    · have hJ₂ : J ∉ dU₂.barcode := mt (Finset.ext_iff.mp hbarU J).mpr hJ₁
      rw [dite_eq_right hJ₂, dite_eq_right hJ₁]
  · have hI₂ : I ∉ dV₂.barcode := mt (Finset.ext_iff.mp hbarV I).mpr hI₁
    rw [dite_eq_right hI₂, dite_eq_right hI₁]

/-- Full isomorphism invariance of `algebraicBlockFunction` across arbitrary persistence
decompositions: if `f : V ⟶ U` and `g : V' ⟶ U'` are isomorphic morphisms
(`f ≫ eU.hom = eV.hom ≫ g`), then for any decompositions `dV` of `V`, `dV'` of `V'`, `dU` of `U`,
`dU'` of `U'`, `algebraicBlockFunction dV' dU' g = algebraicBlockFunction dV dU f`. -/
theorem algebraicBlockFunction_congr_iso {V V' U U' : ℝ ⥤ ModuleCat K}
    (dV : IntervalDecomp V) (dU : IntervalDecomp U)
    (dV' : IntervalDecomp V') (dU' : IntervalDecomp U')
    (eV : V ≅ V') (eU : U ≅ U') (f : V ⟶ U) (g : V' ⟶ U')
    (hcomm : f ≫ eU.hom = eV.hom ≫ g) (I J : PersistenceInterval) :
    algebraicBlockFunction dV' dU' g I J = algebraicBlockFunction dV dU f I J := by
  rw [algebraicBlockFunction_indep_of_decomp (dV.mapIso eV) dV' (dU.mapIso eU) dU' g I J]
  have hsub : restrictedSubmatrixAt (dV.mapIso eV) (dU.mapIso eU) g I =
      restrictedSubmatrixAt dV dU f I := by
    ext r c
    change (if ((dU.mapIso eU).orderIsoFin r).1 ∈
        PersistenceInterval.upperOverlap (dU.mapIso eU).barcode I then
        matrixEntry (dV.mapIso eV) (dU.mapIso eU) g ((dU.mapIso eU).orderIsoFin r) _ else 0) =
      if (dU.orderIsoFin r).1 ∈ PersistenceInterval.upperOverlap dU.barcode I then
        matrixEntry dV dU f (dU.orderIsoFin r) _ else 0
    by_cases hov : (dU.orderIsoFin r).1 ∈ PersistenceInterval.upperOverlap dU.barcode I
    · have hov' : ((dU.mapIso eU).orderIsoFin r).1 ∈
          PersistenceInterval.upperOverlap (dU.mapIso eU).barcode I := hov
      rw [ite_eq_left hov', ite_eq_left hov]
      exact matrixEntry_mapIso dV dU eV eU f g hcomm _ _
    · have hov' : ((dU.mapIso eU).orderIsoFin r).1 ∉
          PersistenceInterval.upperOverlap (dU.mapIso eU).barcode I := hov
      rw [ite_eq_right hov', ite_eq_right hov]
  unfold algebraicBlockFunction
  change (if hI : I ∈ dV.barcode then
    if hJ : J ∈ dU.barcode then
      if ((restrictedSubmatrixAt (dV.mapIso eV) (dU.mapIso eU) g I).columnReduce.columnPivot
          (lastColOfMem (dV.mapIso eV) hI)) =
          some ((dU.mapIso eU).orderIsoFin.symm ⟨J, hJ⟩) then 1 else 0
    else 0
  else 0) = _
  rw [hsub]
  rfl

/-- Full isomorphism invariance of `algebraicBlockTargetSupport`. -/
theorem algebraicBlockTargetSupport_congr_iso {V V' U U' : ℝ ⥤ ModuleCat K}
    (dV : IntervalDecomp V) (dU : IntervalDecomp U)
    (dV' : IntervalDecomp V') (dU' : IntervalDecomp U')
    (eV : V ≅ V') (eU : U ≅ U') (f : V ⟶ U) (g : V' ⟶ U')
    (hcomm : f ≫ eU.hom = eV.hom ≫ g) :
    algebraicBlockTargetSupport dV' dU' g = algebraicBlockTargetSupport dV dU f := by
  classical
  have hbarU : dU.barcode = dU'.barcode := barcode_eq_of_iso dU dU' eU
  have hbarV : dV.barcode = dV'.barcode := barcode_eq_of_iso dV dV' eV
  ext J
  simp only [algebraicBlockTargetSupport, Finset.mem_filter, ← hbarU, ← hbarV,
    algebraicBlockFunction_congr_iso dV dU dV' dU' eV eU f g hcomm]

/-! ### Exact agreement between `blockFunction` and `algebraicBlockFunction` -/

/-- Whenever every interval $J \in \mathbf{B}(U)$ with $a_J \le a_I$ contains $a_I$
(i.e. $\forall J \in \mathbf{B}(U),\, a_J \le a_I \to a_I \in |J|$), every nonzero entry of
`submatrixAt dV dU f I` already lies in a row $J \in \mathbf{B}^-_I$, so
`restrictedSubmatrixAt dV dU f I = submatrixAt dV dU f I`. -/
theorem restrictedSubmatrixAt_eq_submatrixAt_of_birth_mem {V U : ℝ ⥤ ModuleCat K}
    (dV : IntervalDecomp V) (dU : IntervalDecomp U) (f : V ⟶ U) {I : PersistenceInterval}
    (h : ∀ J ∈ dU.barcode, J.birth ≤ I.birth → I.birth ∈ J.toSet) :
    restrictedSubmatrixAt dV dU f I = submatrixAt dV dU f I := by
  classical
  ext r c
  simp only [restrictedSubmatrixAt, submatrixAt_apply, Matrix.of_apply]
  set J := dU.orderIsoFin r
  let ordA := (PersistenceInterval.lowerCorner dV.barcode I).orderIsoOfFin rfl
  have hC_lc := PersistenceInterval.mem_lowerCorner_iff.mp (ordA c).2
  by_cases hov : J.1 ∈ PersistenceInterval.upperOverlap dU.barcode I
  · rw [ite_eq_left hov]
  · rw [ite_eq_right hov]
    by_contra hnz
    obtain ⟨hb, _, hd⟩ := support_of_matrixEntry_ne_zero dV dU f (Ne.symm hnz)
    have hJ_birth : J.1.birth ≤ I.birth := hb.trans hC_lc.2.1
    have hJ_mem : I.birth ∈ J.1.toSet := h J.1 J.2 hJ_birth
    have hJ_right : J.1.right ≤ I.right := hd.trans hC_lc.2.2
    exact hov (PersistenceInterval.mem_upperOverlap_iff.mpr ⟨J.2, hJ_mem, hJ_right⟩)

/-- Under the overlap condition $\forall J \in \mathbf{B}(U),\, a_J \le a_I \to a_I \in |J|$,
`blockFunction` agrees identically with `algebraicBlockFunction`. -/
theorem blockFunction_eq_algebraicBlockFunction_of_birth_mem {V U : ℝ ⥤ ModuleCat K}
    (dV : IntervalDecomp V) (dU : IntervalDecomp U) (f : V ⟶ U) {I : PersistenceInterval}
    (h : ∀ J ∈ dU.barcode, J.birth ≤ I.birth → I.birth ∈ J.toSet) (J : PersistenceInterval) :
    blockFunction dV dU f I J = algebraicBlockFunction dV dU f I J := by
  rw [blockFunction_def]
  unfold algebraicBlockFunction
  rw [restrictedSubmatrixAt_eq_submatrixAt_of_birth_mem dV dU f h]
  split_ifs <;> rfl

/-- In particular, when every interval in `dV.barcode` has birth `0` and every interval in
`dU.barcode` has nonnegative birth `0 ≤ J.birth` (both of which hold unconditionally for
Vietoris–Rips persistent homology), `blockFunction = algebraicBlockFunction` everywhere, and
`blockTargetSupport = algebraicBlockTargetSupport`. -/
theorem blockFunction_eq_algebraicBlockFunction_of_birth_zero {V U : ℝ ⥤ ModuleCat K}
    (dV : IntervalDecomp V) (dU : IntervalDecomp U) (f : V ⟶ U)
    (hV : ∀ I ∈ dV.barcode, I.birth = 0) (hU : ∀ J ∈ dU.barcode, 0 ≤ J.birth)
    (I J : PersistenceInterval) :
    blockFunction dV dU f I J = algebraicBlockFunction dV dU f I J := by
  by_cases hI : I ∈ dV.barcode
  · refine blockFunction_eq_algebraicBlockFunction_of_birth_mem dV dU f (fun L hLU hL ↦ ?_) J
    rw [hV I hI] at hL ⊢
    exact (le_antisymm hL (hU L hLU)) ▸ L.birth_mem_toSet
  · rw [blockFunction_eq_zero_of_notMem_left dV dU f hI J]
    simp [algebraicBlockFunction, hI]

/-- Under `hV : ∀ I ∈ dV.barcode, I.birth = 0` and `hU : ∀ J ∈ dU.barcode, 0 ≤ J.birth`,
`blockTargetSupport dV dU f = algebraicBlockTargetSupport dV dU f`. -/
theorem blockTargetSupport_eq_algebraicBlockTargetSupport_of_birth_zero {V U : ℝ ⥤ ModuleCat K}
    (dV : IntervalDecomp V) (dU : IntervalDecomp U) (f : V ⟶ U)
    (hV : ∀ I ∈ dV.barcode, I.birth = 0) (hU : ∀ J ∈ dU.barcode, 0 ≤ J.birth) :
    blockTargetSupport dV dU f = algebraicBlockTargetSupport dV dU f := by
  classical
  ext J
  simp only [mem_blockTargetSupport_iff, algebraicBlockTargetSupport, Finset.mem_filter]
  refine and_congr_right fun _ ↦ exists_congr fun I ↦ and_congr_right fun _ ↦ ?_
  rw [blockFunction_eq_algebraicBlockFunction_of_birth_zero dV dU f hV hU I J]

end BasisInvariance

end IntervalDecomp

end AlgebraicTopology
