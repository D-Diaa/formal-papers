module

public import PaperLib.Analysis.OperatorAlgebraClassification.UnitaryK1
public import PaperLib.Analysis.OperatorAlgebraClassification.MatrixK0
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Non-Unital $K$-Theory via Unitizations and Normalization

Defines non-unital $K$-theory `NK0` and `NK1` for non-unital $C^*$-algebras via `Unitization ℂ A`,
establishes functoriality, homotopy invariance, agreement with `StarProjection.OrderedK0` and
`K1Group` for unital $C^*$-algebras, standard normalized representatives of elements of `NK0` and
`NK1`, and unitary equivalence of stably equivalent projections.

## Main declarations

- `CStarAlgebra.unitizationFstHom`, `CStarAlgebra.unitizationInlHom`,
  `CStarAlgebra.unitizationUnitalEquiv`: scalar augmentation, scalar inclusion, and unital
  splitting $R^{+1} \simeq_{\star a} R \times \mathbb{C}$.
- `CStarAlgebra.NK0`, `CStarAlgebra.NK0.map`, `CStarAlgebra.NK0.congr`,
  `CStarAlgebra.NK0.map_eq_of_homotopy`, `CStarAlgebra.NK0.unitalEquiv`,
  `CStarAlgebra.NK0.unitalEquiv_map`, `CStarAlgebra.NK0.nontrivial_complex`,
  `CStarAlgebra.NK0.orthogonalAddHom`: non-unital $K_0$-theory, functoriality, homotopy
  invariance, agreement with unital $K_0$, non-vacuity on $\mathbb{C}$, and orthogonal sums.
- `CStarAlgebra.NK1`, `CStarAlgebra.NK1.map`, `CStarAlgebra.NK1.congr`,
  `CStarAlgebra.NK1.map_eq_of_homotopy`, `CStarAlgebra.NK1.unitalEquiv`,
  `CStarAlgebra.NK1.unitalEquiv_map`: non-unital $K_1$-theory, functoriality, homotopy invariance,
  and agreement with unital $K_1$.
- `CStarAlgebra.stdScalarProj`, `CStarAlgebra.exists_unitary_conj_eq_stdScalarProj_complex`,
  `CStarAlgebra.exists_normalized_nk0`, `CStarAlgebra.exists_normalized_nk1`,
  `CStarAlgebra.exists_unitary_finBlockDiag_zero_of_mvn`,
  `CStarAlgebra.exists_unitary_stabilized_of_k0OfProj_eq`: standard normalized representatives in
  `NK0` and `NK1`, and stabilized unitary equivalence of projections with equal $K_0$-classes.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Matrix Topology

namespace CStarAlgebra

section UnitizationCore

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- The canonical scalar augmentation $\mathrm{fst} : A^{+1} \to^{\star}_1 \mathbb{C}$. -/
def unitizationFstHom : Unitization ℂ A →⋆ₐ[ℂ] ℂ :=
  Unitization.starLift (0 : A →⋆ₙₐ[ℂ] ℂ)

/-- The canonical scalar inclusion $\mathrm{inl} : \mathbb{C} \to^{\star}_1 A^{+1}$. -/
def unitizationInlHom : ℂ →⋆ₐ[ℂ] Unitization ℂ A where
  toFun := Unitization.inl
  map_one' := Unitization.inl_one (R := ℂ) (A := A)
  map_mul' r₁ r₂ := Unitization.inl_mul (A := A) r₁ r₂
  map_zero' := Unitization.inl_zero (R := ℂ) (A := A)
  map_add' r₁ r₂ := Unitization.inl_add (A := A) r₁ r₂
  commutes' _ := rfl
  map_star' r := Unitization.inl_star (A := A) r

/-- Evaluation formula for the scalar augmentation `unitizationFstHom A`. -/
@[simp]
theorem unitizationFstHom_apply (x : Unitization ℂ A) :
    unitizationFstHom A x = x.fst := by
  change (0 : A →ₙₐ[ℂ] ℂ).toAlgHom x = x.fst
  rw [NonUnitalAlgHom.toAlgHom_zero]

/-- Evaluation formula for the scalar inclusion `unitizationInlHom A`. -/
@[simp]
theorem unitizationInlHom_apply (c : ℂ) :
    unitizationInlHom A c = Unitization.inl c := rfl

/-- The scalar augmentation is a left inverse to the scalar inclusion. -/
@[simp]
theorem unitizationFstHom_comp_inl :
    (unitizationFstHom A).comp (unitizationInlHom A) = StarAlgHom.id ℂ ℂ := by
  ext c; simp

/-- Unitized $*$-homomorphisms commute with the scalar augmentation. -/
@[simp]
theorem unitizationFstHom_comp_starMap {B : Type*} [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) :
    (unitizationFstHom B).comp (Unitization.starMap φ) = unitizationFstHom A := by
  ext a; simp

/-- Unitized $*$-homomorphisms intertwine the scalar inclusions. -/
@[simp]
theorem starMap_comp_unitizationInlHom {B : Type*} [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) :
    (Unitization.starMap φ).comp (unitizationInlHom A) = unitizationInlHom B := by
  apply StarAlgHom.ext
  intro c
  ext <;> simp [Unitization.algebraMap_eq_inl]

/-- For a unital $C^*$-algebra $R$, $R^{+1} \simeq_{\star a} R \times \mathbb{C}$ via
$(c, a) \mapsto (a + c \cdot 1_R, c)$. -/
def unitizationUnitalEquiv (R : Type*) [CStarAlgebra R] :
    Unitization ℂ R ≃⋆ₐ[ℂ] R × ℂ where
  toFun x := (x.snd + algebraMap ℂ R x.fst, x.fst)
  invFun p := Unitization.inl p.2 + Unitization.inr (p.1 - algebraMap ℂ R p.2)
  left_inv x := by ext <;> simp
  right_inv p := by ext <;> simp
  map_mul' x y := by
    ext
    · simp only [Prod.fst_mul, Unitization.snd_mul, Unitization.fst_mul, map_mul,
        Algebra.smul_def]
      rw [add_mul, mul_add, mul_add, Algebra.commutes y.fst x.snd]
      abel
    · simp
  map_add' x y := by
    ext
    · simp only [Prod.fst_add, Unitization.snd_add, Unitization.fst_add, map_add]
      abel
    · simp
  map_smul' c x := by
    ext
    · change c • x.snd + algebraMap ℂ R (c * x.fst) = c • (x.snd + algebraMap ℂ R x.fst)
      rw [smul_add, map_mul, Algebra.smul_def, Algebra.smul_def]
    · simp
  map_star' x := by
    ext
    · change star x.snd + algebraMap ℂ R (star x.fst) = star (x.snd + algebraMap ℂ R x.fst)
      rw [star_add, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        star_smul, star_one]
    · simp

/-- Forward formula for the unital unitization splitting `unitizationUnitalEquiv R`. -/
@[simp]
theorem unitizationUnitalEquiv_apply {R : Type*} [CStarAlgebra R] (x : Unitization ℂ R) :
    unitizationUnitalEquiv R x = (x.snd + algebraMap ℂ R x.fst, x.fst) := rfl

/-- Inverse formula for the unital unitization splitting `(unitizationUnitalEquiv R).symm`. -/
@[simp]
theorem unitizationUnitalEquiv_symm_apply {R : Type*} [CStarAlgebra R] (p : R × ℂ) :
    (unitizationUnitalEquiv R).symm p =
      Unitization.inl p.2 + Unitization.inr (p.1 - algebraMap ℂ R p.2) := rfl

end UnitizationCore

/-- Non-unital $K_0$-group
$NK_0(A) \coloneqq \ker(K_0(\mathrm{fst}) : K_0(A^{+1}) \to K_0(\mathbb{C}))$. -/
abbrev NK0 (A : Type*) [NonUnitalCStarAlgebra A] : Type _ :=
  AddMonoidHom.ker (StarProjection.OrderedK0.map (unitizationFstHom A))

/-- Non-unital $K_1$-group $NK_1(A) \coloneqq K_1(A^{+1})$. -/
@[nolint unusedArguments]
abbrev NK1 (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Type _ :=
  K1Group (Unitization ℂ A)

/-- Helper lemma: equal projection matrices define equal $K_0$-classes. -/
lemma k0OfProj_eq_of_eq {R : Type*} [NonUnitalSemiring R] [StarRing R] {n : ℕ}
    {p q : Matrix (Fin n) (Fin n) R} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : p = q) : StarProjection.k0OfProj p hp = StarProjection.k0OfProj q hq := by
  subst h; rfl

/-- Helper lemma: equal projection matrices define equal `ProjectionMonoid` classes. -/
lemma ofProj_eq_of_eq {R : Type*} [NonUnitalSemiring R] [StarRing R] {n : ℕ}
    {p q : Matrix (Fin n) (Fin n) R} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : p = q) :
    StarProjection.ProjectionMonoid.ofProj p hp = StarProjection.ProjectionMonoid.ofProj q hq := by
  subst h; rfl

private def toNonUnitalStarRingHom {R S : Type*}
    [NonUnitalSemiring R] [StarRing R] [NonUnitalSemiring S] [StarRing S]
    {F : Type*} [FunLike F R S] [NonUnitalRingHomClass F R S] [StarHomClass F R S]
    (φ : F) : R →⋆ₙ+* S where
  toFun := φ
  map_zero' := map_zero φ
  map_add' := map_add φ
  map_mul' := map_mul φ
  map_star' := map_star φ

private lemma orderedK0_map_comp_apply {R S T : Type*}
    [NonUnitalSemiring R] [StarRing R] [NonUnitalSemiring S] [StarRing S]
    [NonUnitalSemiring T] [StarRing T]
    {F G : Type*} [FunLike F R S] [NonUnitalRingHomClass F R S] [StarHomClass F R S]
    [FunLike G S T] [NonUnitalRingHomClass G S T] [StarHomClass G S T]
    (ψ : G) (φ : F) (x : StarProjection.OrderedK0 R) :
    StarProjection.OrderedK0.map ψ (StarProjection.OrderedK0.map φ x) =
      StarProjection.OrderedK0.map
        ((toNonUnitalStarRingHom ψ).comp (toNonUnitalStarRingHom φ)) x := by
  rw [StarProjection.OrderedK0.map_comp, AddMonoidHom.comp_apply]
  have h1 := DFunLike.congr_fun
    (StarProjection.OrderedK0.map_congr (φ := φ) (ψ := toNonUnitalStarRingHom φ)
      fun _ ↦ rfl) x
  have h2 := DFunLike.congr_fun
    (StarProjection.OrderedK0.map_congr (φ := ψ) (ψ := toNonUnitalStarRingHom ψ)
      fun _ ↦ rfl) (StarProjection.OrderedK0.map φ x)
  rw [h2, h1]

private lemma orderedK0_map_zero_hom {R S : Type*}
    [NonUnitalSemiring R] [StarRing R] [NonUnitalSemiring S] [StarRing S]
    (x : StarProjection.OrderedK0 R) :
    StarProjection.OrderedK0.map (0 : R →⋆ₙ+* S) x = 0 := by
  have h : StarProjection.OrderedK0.map (0 : R →⋆ₙ+* S) = 0 := by
    refine StarProjection.OrderedK0.hom_ext fun y ↦ ?_
    refine StarProjection.ProjectionMonoid.ind (fun P ↦ ?_) y
    change StarProjection.OrderedK0.map (0 : R →⋆ₙ+* S)
      (StarProjection.k0OfProj P.proj P.isStarProjection) = 0
    rw [StarProjection.OrderedK0.map_k0OfProj]
    have hzm : P.proj.map (0 : R →⋆ₙ+* S) = 0 := Matrix.ext fun _ _ ↦ rfl
    exact (k0OfProj_eq_of_eq _ (.zero _) hzm).trans (StarProjection.k0OfProj_zero P.size)
  exact DFunLike.congr_fun h x

/-- Continuity of `t ↦ Unitization.starMap (H t) x` for a pointwise continuous path `H`. -/
lemma continuous_starMap_path {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] {H : unitInterval → (A →⋆ₙₐ[ℂ] B)}
    (hcont : ∀ a : A, Continuous fun t ↦ H t a) (x : Unitization ℂ A) :
    Continuous fun t ↦ Unitization.starMap (H t) x := by
  have heq : (fun t ↦ Unitization.starMap (H t) x) =
      fun t ↦ algebraMap ℂ (Unitization ℂ B) x.fst + Unitization.inr (H t x.snd) := by
    funext t
    rw [Unitization.starMap_apply]
  rw [heq]
  exact continuous_const.add (Unitization.continuous_inr.comp (hcont x.snd))

namespace NK0

section Functoriality

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- Functorial group homomorphism $NK_0(\varphi) : NK_0(A) \to_+ NK_0(B)$. -/
noncomputable def map (φ : A →⋆ₙₐ[ℂ] B) : NK0 A →+ NK0 B where
  toFun g :=
    ⟨StarProjection.OrderedK0.map (Unitization.starMap φ) g.1, by
      change StarProjection.OrderedK0.map (unitizationFstHom B)
        (StarProjection.OrderedK0.map (Unitization.starMap φ) g.1) = 0
      rw [orderedK0_map_comp_apply]
      have hcongr := DFunLike.congr_fun
        (StarProjection.OrderedK0.map_congr
          (φ := (toNonUnitalStarRingHom (unitizationFstHom B)).comp
            (toNonUnitalStarRingHom (Unitization.starMap φ)))
          (ψ := unitizationFstHom A) fun x ↦ by
            change unitizationFstHom B (Unitization.starMap φ x) = unitizationFstHom A x
            simp [Unitization.algebraMap_eq_inl]) g.1
      rw [hcongr]
      exact g.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)

/-- Underlying $K_0(A^{+1})$ formula for `NK0.map φ`. -/
@[simp]
theorem coe_map (φ : A →⋆ₙₐ[ℂ] B) (g : NK0 A) :
    (map φ g : StarProjection.OrderedK0 (Unitization ℂ B)) =
      StarProjection.OrderedK0.map (Unitization.starMap φ) g.1 := rfl

/-- Functoriality on identities: $NK_0(\mathrm{id}_A) = \mathrm{id}_{NK_0(A)}$. -/
@[simp]
theorem map_id : map (NonUnitalStarAlgHom.id ℂ A) = AddMonoidHom.id (NK0 A) := by
  ext g
  change StarProjection.OrderedK0.map (Unitization.starMap (NonUnitalStarAlgHom.id ℂ A)) g.1 = g.1
  rw [Unitization.starMap_id]
  exact (DFunLike.congr_fun
    (StarProjection.OrderedK0.map_congr (φ := StarAlgHom.id ℂ (Unitization ℂ A))
      (ψ := NonUnitalStarRingHom.id (Unitization ℂ A)) fun _ ↦ rfl) g.1).trans
    (by simp)

/-- Functoriality of $NK_0$ under composition of non-unital $*$-homomorphisms. -/
@[simp]
theorem map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  ext g
  change StarProjection.OrderedK0.map (Unitization.starMap (ψ.comp φ)) g.1 =
    StarProjection.OrderedK0.map (Unitization.starMap ψ)
      (StarProjection.OrderedK0.map (Unitization.starMap φ) g.1)
  rw [orderedK0_map_comp_apply]
  exact DFunLike.congr_fun
    (StarProjection.OrderedK0.map_congr fun x ↦ by
      change Unitization.starMap (ψ.comp φ) x =
        Unitization.starMap ψ (Unitization.starMap φ x)
      rw [Unitization.starMap_comp]; rfl) g.1

/-- Pointwise equal non-unital $*$-homomorphisms induce identical maps on $NK_0$. -/
theorem map_congr {φ ψ : A →⋆ₙₐ[ℂ] B} (h : ∀ a, φ a = ψ a) : map φ = map ψ := by
  have heq : φ = ψ := NonUnitalStarAlgHom.ext h
  subst heq; rfl

/-- Isomorphism $NK_0(A) \simeq_+ NK_0(B)$ induced by a non-unital $*$-isomorphism. -/
noncomputable def congr (e : A ≃⋆ₐ[ℂ] B) : NK0 A ≃+ NK0 B where
  toFun := map e.toNonUnitalStarAlgHom
  invFun := map e.symm.toNonUnitalStarAlgHom
  left_inv x := by
    have h := DFunLike.congr_fun (map_comp e.symm.toNonUnitalStarAlgHom e.toNonUnitalStarAlgHom) x
    rw [show e.symm.toNonUnitalStarAlgHom.comp e.toNonUnitalStarAlgHom =
      NonUnitalStarAlgHom.id ℂ A by ext; simp, map_id] at h
    exact h.symm
  right_inv y := by
    have h := DFunLike.congr_fun (map_comp e.toNonUnitalStarAlgHom e.symm.toNonUnitalStarAlgHom) y
    rw [show e.toNonUnitalStarAlgHom.comp e.symm.toNonUnitalStarAlgHom =
      NonUnitalStarAlgHom.id ℂ B by ext; simp, map_id] at h
    exact h.symm
  map_add' := (map e.toNonUnitalStarAlgHom).map_add'

/-- Homotopy invariance of $NK_0$ along pointwise continuous paths of $*$-homomorphisms. -/
theorem map_eq_of_homotopy {H : unitInterval → (A →⋆ₙₐ[ℂ] B)}
    (hcont : ∀ a : A, Continuous fun t ↦ H t a) : map (H 0) = map (H 1) := by
  ext g
  exact DFunLike.congr_fun
    (StarProjection.OrderedK0.map_eq_of_homotopy
      (φ := fun t ↦ Unitization.starMap (H t)) (continuous_starMap_path hcont)) g.1

/-- Homotopic non-unital $*$-homomorphisms induce identical maps on $NK_0$. -/
theorem map_eq_of_homotopic {φ₀ φ₁ : A →⋆ₙₐ[ℂ] B}
    (h : HomotopicNonUnitalStarAlgHom φ₀ φ₁) : map φ₀ = map φ₁ := by
  rcases h with ⟨H, hc, rfl, rfl⟩
  exact map_eq_of_homotopy hc

/-- The zero $*$-homomorphism induces the zero map on $NK_0$. -/
@[simp]
theorem map_zero_hom : map (0 : A →⋆ₙₐ[ℂ] B) = 0 := by
  ext g
  change StarProjection.OrderedK0.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] B)) g.1 = 0
  have hfac : ∀ x : Unitization ℂ A,
      Unitization.starMap (0 : A →⋆ₙₐ[ℂ] B) x =
        unitizationInlHom B (unitizationFstHom A x) := fun x ↦ by
    ext
    · simp [Unitization.algebraMap_eq_inl]
    · simp [Unitization.algebraMap_eq_inl]
  rw [DFunLike.congr_fun (StarProjection.OrderedK0.map_congr
    (ψ := (toNonUnitalStarRingHom (unitizationInlHom B)).comp
      (toNonUnitalStarRingHom (unitizationFstHom A))) hfac) g.1,
    ← orderedK0_map_comp_apply, g.2, map_zero]

/-- Auxiliary decomposition of $K_0(R^{+1})$ as $K_0(R) \times K_0(\mathbb{C})$ for unital $R$. -/
noncomputable def unitalUnitizationK0Equiv (R : Type*) [CStarAlgebra R] :
    StarProjection.OrderedK0 (Unitization ℂ R) ≃+
      StarProjection.OrderedK0 R × StarProjection.OrderedK0 ℂ :=
  (StarProjection.OrderedK0.congrStarAlgEquiv (unitizationUnitalEquiv R)).trans
    (StarProjection.OrderedK0.prodAddEquiv (A := R) (B := ℂ))

private lemma unitalUnitizationK0Equiv_fst {R : Type*} [CStarAlgebra R]
    (g : StarProjection.OrderedK0 (Unitization ℂ R)) :
    (unitalUnitizationK0Equiv R g).1 =
      StarProjection.OrderedK0.map
        (StarProjection.ProjectionMonoid.fstStarRingHom (A := R) (B := ℂ))
        (StarProjection.OrderedK0.map (unitizationUnitalEquiv R).toStarAlgHom g) := rfl

private lemma unitalUnitizationK0Equiv_snd {R : Type*} [CStarAlgebra R]
    (g : StarProjection.OrderedK0 (Unitization ℂ R)) :
    (unitalUnitizationK0Equiv R g).2 =
      StarProjection.OrderedK0.map (unitizationFstHom R) g := by
  change StarProjection.OrderedK0.map
      (StarProjection.ProjectionMonoid.sndStarRingHom (A := R) (B := ℂ))
      (StarProjection.OrderedK0.map (unitizationUnitalEquiv R).toStarAlgHom g) = _
  rw [orderedK0_map_comp_apply]
  refine DFunLike.congr_fun (StarProjection.OrderedK0.map_congr fun x ↦ ?_) g
  change x.fst = unitizationFstHom R x
  simp

/-- For any unital $C^*$-algebra $R$, $NK_0(R)$ is canonically isomorphic to `OrderedK0 R`. -/
noncomputable def unitalEquiv (R : Type*) [CStarAlgebra R] :
    NK0 R ≃+ StarProjection.OrderedK0 R where
  toFun g := (unitalUnitizationK0Equiv R g.1).1
  invFun x :=
    ⟨(unitalUnitizationK0Equiv R).symm (x, 0), by
      change StarProjection.OrderedK0.map (unitizationFstHom R)
        ((unitalUnitizationK0Equiv R).symm (x, 0)) = 0
      rw [← unitalUnitizationK0Equiv_snd, (unitalUnitizationK0Equiv R).apply_symm_apply]⟩
  left_inv g := Subtype.ext <| by
    dsimp only
    have h2 : (unitalUnitizationK0Equiv R g.1).2 = 0 :=
      (unitalUnitizationK0Equiv_snd g.1).trans g.2
    rw [show ((unitalUnitizationK0Equiv R g.1).1, (0 : StarProjection.OrderedK0 ℂ)) =
      unitalUnitizationK0Equiv R g.1 from Prod.ext rfl h2.symm,
      (unitalUnitizationK0Equiv R).symm_apply_apply]
  right_inv x := by
    dsimp only
    rw [(unitalUnitizationK0Equiv R).apply_symm_apply]
  map_add' x y := by
    rw [AddSubgroup.coe_add, map_add]; rfl

/-- Helper formula for `unitalEquiv`. -/
theorem unitalEquiv_apply {R : Type*} [CStarAlgebra R] (g : NK0 R) :
    unitalEquiv R g =
      StarProjection.OrderedK0.map
        (StarProjection.ProjectionMonoid.fstStarRingHom (A := R) (B := ℂ))
        (StarProjection.OrderedK0.map (unitizationUnitalEquiv R).toStarAlgHom g.1) := rfl

/-- Naturality of `NK0.unitalEquiv` with respect to unital $*$-homomorphisms. -/
theorem unitalEquiv_map {R S : Type*} [CStarAlgebra R] [CStarAlgebra S]
    (φ : R →⋆ₐ[ℂ] S) (g : NK0 R) :
    unitalEquiv S (map φ.toNonUnitalStarAlgHom g) =
      StarProjection.OrderedK0.map φ (unitalEquiv R g) := by
  simp only [unitalEquiv_apply, coe_map]
  rw [orderedK0_map_comp_apply, orderedK0_map_comp_apply,
    orderedK0_map_comp_apply, orderedK0_map_comp_apply]
  refine DFunLike.congr_fun (StarProjection.OrderedK0.map_congr fun x ↦ ?_) g.1
  change (Unitization.starMap φ.toNonUnitalStarAlgHom x).snd +
      algebraMap ℂ S (Unitization.starMap φ.toNonUnitalStarAlgHom x).fst =
    φ (x.snd + algebraMap ℂ R x.fst)
  simp only [Unitization.starMap_apply, Unitization.algebraMap_eq_inl,
    Unitization.snd_add, Unitization.snd_inl, zero_add, Unitization.snd_inr,
    Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero, map_add,
    AlgHomClass.commutes]
  rfl

/-- For a unital $C^*$-algebra $R$, `(unitalEquiv R).symm g` is the pushforward along `inr`. -/
theorem coe_unitalEquiv_symm {R : Type*} [CStarAlgebra R]
    (g : StarProjection.OrderedK0 R) :
    ((unitalEquiv R).symm g).1 =
      StarProjection.OrderedK0.map (Unitization.inrNonUnitalStarAlgHom ℂ R) g := by
  apply (unitalUnitizationK0Equiv R).injective
  have hl : unitalUnitizationK0Equiv R ((unitalEquiv R).symm g).1 = (g, 0) :=
    (unitalUnitizationK0Equiv R).apply_symm_apply (g, 0)
  rw [hl]
  refine Prod.ext ?_ ?_
  · symm
    rw [unitalUnitizationK0Equiv_fst, orderedK0_map_comp_apply, orderedK0_map_comp_apply]
    exact (DFunLike.congr_fun (StarProjection.OrderedK0.map_congr
      (ψ := NonUnitalStarRingHom.id R) fun r ↦ by
        change r + algebraMap ℂ R 0 = r; simp) g).trans (by simp)
  · symm
    rw [unitalUnitizationK0Equiv_snd, orderedK0_map_comp_apply]
    exact (DFunLike.congr_fun (StarProjection.OrderedK0.map_congr
      (ψ := (0 : R →⋆ₙ+* ℂ)) fun r ↦ by
        change unitizationFstHom R (Unitization.inr r) = 0; simp) g).trans
      (orderedK0_map_zero_hom g)

end Functoriality

/-- Non-vacuity witness: $NK_0(\mathbb{C}) \simeq_+ K_0(\mathbb{C}) \simeq_+ \mathbb{Z}$ is
nontrivial. -/
theorem nontrivial_complex : Nontrivial (NK0 ℂ) :=
  ⟨(unitalEquiv ℂ).symm (StarProjection.k0Unit ℂ), 0, fun h ↦
    StarProjection.k0Unit_ne_zero_of_isStablyFinite StarProjection.isStablyFinite_complex <| by
      simpa using congrArg (unitalEquiv ℂ) h⟩

/-- Non-unital $*$-homomorphism `fst` from a product $A \times B$. -/
def prodFstHom (A B : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    (A × B) →⋆ₙₐ[ℂ] A where
  toFun := Prod.fst
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Non-unital $*$-homomorphism `snd` from a product $A \times B$. -/
def prodSndHom (A B : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    (A × B) →⋆ₙₐ[ℂ] B where
  toFun := Prod.snd
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Non-unital $*$-homomorphism `inl : a ↦ (a, 0)` into $A \times B$. -/
def prodInlHom (A B : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    A →⋆ₙₐ[ℂ] A × B where
  toFun a := (a, 0)
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_star' _ := by ext <;> simp

/-- Non-unital $*$-homomorphism `inr : b ↦ (0, b)` into $A \times B$. -/
def prodInrHom (A B : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    B →⋆ₙₐ[ℂ] A × B where
  toFun b := (0, b)
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_star' _ := by ext <;> simp

/-- Diagonal non-unital $*$-homomorphism `a ↦ (a, a)`. -/
def prodDiagHom (A : Type*) [NonUnitalCStarAlgebra A] : A →⋆ₙₐ[ℂ] A × A where
  toFun a := (a, a)
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

section OrthogonalSums

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Sum of two orthogonal non-unital $*$-homomorphisms $\varphi, \psi : A \to B$ as a
$*$-homomorphism from $A \times A$ into $B$. -/
def orthogonalPairHom {φ ψ : A →⋆ₙₐ[ℂ] B} (horth : ∀ a b, φ a * ψ b = 0) :
    (A × A) →⋆ₙₐ[ℂ] B where
  toFun p := φ p.1 + ψ p.2
  map_mul' p q := by
    have hrev : ∀ a b, ψ a * φ b = 0 := fun a b ↦ by
      have h := congrArg star (horth (star b) (star a))
      simpa [star_mul, map_star] using h
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, add_mul, mul_add, horth, hrev, add_zero,
      zero_add]
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' c p := by simp [smul_add]
  map_star' p := by simp [map_star]

/-- Sum of two orthogonal non-unital $*$-homomorphisms $\varphi, \psi : A \to B$. -/
def orthogonalAddHom {φ ψ : A →⋆ₙₐ[ℂ] B} (horth : ∀ a b, φ a * ψ b = 0) :
    A →⋆ₙₐ[ℂ] B :=
  (orthogonalPairHom horth).comp (prodDiagHom A)

/-- Definitional unfolding of `NK0.orthogonalAddHom`. -/
lemma orthogonalAddHom_def {φ ψ : A →⋆ₙₐ[ℂ] B} (horth : ∀ a b, φ a * ψ b = 0) :
    orthogonalAddHom horth = (orthogonalPairHom horth).comp (prodDiagHom A) := rfl

/-- Evaluation formula for the orthogonal sum `NK0.orthogonalAddHom horth`. -/
@[simp]
theorem orthogonalAddHom_apply {φ ψ : A →⋆ₙₐ[ℂ] B} (horth : ∀ a b, φ a * ψ b = 0) (a : A) :
    orthogonalAddHom horth a = φ a + ψ a := rfl

end OrthogonalSums

end NK0

namespace NK1

section Functoriality

variable {A B C : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- Functorial group homomorphism $NK_1(\varphi) : NK_1(A) \to_+ NK_1(B)$. -/
noncomputable def map (φ : A →⋆ₙₐ[ℂ] B) : NK1 A →+ NK1 B :=
  K1Group.map (Unitization.starMap φ)

/-- Functoriality on identities: $NK_1(\mathrm{id}_A) = \mathrm{id}_{NK_1(A)}$. -/
@[simp]
theorem map_id : map (NonUnitalStarAlgHom.id ℂ A) = AddMonoidHom.id (NK1 A) := by
  rw [map, Unitization.starMap_id, K1Group.map_id]

/-- Functoriality of $NK_1$ under composition of non-unital $*$-homomorphisms. -/
@[simp]
theorem map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  rw [map, Unitization.starMap_comp, K1Group.map_comp]; rfl

/-- Pointwise equal non-unital $*$-homomorphisms induce identical maps on $NK_1$. -/
theorem map_congr {φ ψ : A →⋆ₙₐ[ℂ] B} (h : ∀ a, φ a = ψ a) : map φ = map ψ := by
  have heq : φ = ψ := NonUnitalStarAlgHom.ext h
  subst heq; rfl

/-- Isomorphism $NK_1(A) \simeq_+ NK_1(B)$ induced by a non-unital $*$-isomorphism. -/
noncomputable def congr (e : A ≃⋆ₐ[ℂ] B) : NK1 A ≃+ NK1 B where
  toFun := map e.toNonUnitalStarAlgHom
  invFun := map e.symm.toNonUnitalStarAlgHom
  left_inv x := by
    have h := DFunLike.congr_fun (map_comp e.symm.toNonUnitalStarAlgHom e.toNonUnitalStarAlgHom) x
    rw [show e.symm.toNonUnitalStarAlgHom.comp e.toNonUnitalStarAlgHom =
      NonUnitalStarAlgHom.id ℂ A by ext; simp, map_id] at h
    exact h.symm
  right_inv y := by
    have h := DFunLike.congr_fun (map_comp e.toNonUnitalStarAlgHom e.symm.toNonUnitalStarAlgHom) y
    rw [show e.toNonUnitalStarAlgHom.comp e.symm.toNonUnitalStarAlgHom =
      NonUnitalStarAlgHom.id ℂ B by ext; simp, map_id] at h
    exact h.symm
  map_add' := (map e.toNonUnitalStarAlgHom).map_add'

/-- Homotopy invariance of $NK_1$. -/
theorem map_eq_of_homotopy {H : unitInterval → (A →⋆ₙₐ[ℂ] B)}
    (hcont : ∀ a : A, Continuous fun t ↦ H t a) : map (H 0) = map (H 1) :=
  K1Group.map_eq_of_homotopy
    (φ := fun t ↦ Unitization.starMap (H t)) (continuous_starMap_path hcont)

/-- Homotopic non-unital $*$-homomorphisms induce identical maps on $NK_1$. -/
theorem map_eq_of_homotopic {φ₀ φ₁ : A →⋆ₙₐ[ℂ] B}
    (h : HomotopicNonUnitalStarAlgHom φ₀ φ₁) : map φ₀ = map φ₁ := by
  rcases h with ⟨H, hc, rfl, rfl⟩
  exact map_eq_of_homotopy hc

/-- The zero $*$-homomorphism induces the zero map on $NK_1$. -/
@[simp]
theorem map_zero_hom : map (0 : A →⋆ₙₐ[ℂ] B) = 0 := by
  ext x
  change K1Group.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] B)) x = 0
  have hfac : Unitization.starMap (0 : A →⋆ₙₐ[ℂ] B) =
      (unitizationInlHom B).comp (unitizationFstHom A) := by
    ext y
    · simp
    · simp
  rw [hfac, K1Group.map_comp, AddMonoidHom.comp_apply]
  have h0 : K1Group.map (unitizationFstHom A) x = 0 :=
    @Subsingleton.elim _ K1Group.subsingleton_complex _ _
  rw [h0, map_zero]

/-- Auxiliary decomposition of $NK_1(R)$ as $K_1(R) \times K_1(\mathbb{C})$ for unital $R$. -/
noncomputable def unitalUnitizationK1Equiv (R : Type*)
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] :
    NK1 R ≃+ K1Group R × K1Group ℂ :=
  (K1Group.congr (unitizationUnitalEquiv R)).trans (K1Group.prodAddEquiv (A := R) (B := ℂ))

/-- For any unital $C^*$-algebra $R$, $NK_1(R) \simeq_+ K_1(R)$. -/
noncomputable def unitalEquiv (R : Type*) [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] :
    NK1 R ≃+ K1Group R where
  toFun x := (unitalUnitizationK1Equiv R x).1
  invFun y := (unitalUnitizationK1Equiv R).symm (y, 0)
  left_inv x := by
    dsimp only
    have h2 : (unitalUnitizationK1Equiv R x).2 = 0 :=
      @Subsingleton.elim _ K1Group.subsingleton_complex _ _
    rw [show ((unitalUnitizationK1Equiv R x).1, (0 : K1Group ℂ)) = unitalUnitizationK1Equiv R x
      from Prod.ext rfl h2.symm, (unitalUnitizationK1Equiv R).symm_apply_apply]
  right_inv y := by
    dsimp only
    rw [(unitalUnitizationK1Equiv R).apply_symm_apply]
  map_add' x y := by
    rw [map_add]; rfl

/-- Naturality of `NK1.unitalEquiv` with respect to unital $*$-homomorphisms. -/
theorem unitalEquiv_map {R S : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    [CStarAlgebra S] [PartialOrder S] [StarOrderedRing S]
    (φ : R →⋆ₐ[ℂ] S) (x : NK1 R) :
    unitalEquiv S (map φ.toNonUnitalStarAlgHom x) =
      K1Group.map φ (unitalEquiv R x) := by
  change K1Group.map (StarAlgHom.fst ℂ S ℂ)
      (K1Group.map (unitizationUnitalEquiv S).toStarAlgHom
        (K1Group.map (Unitization.starMap φ.toNonUnitalStarAlgHom) x)) =
    K1Group.map φ
      (K1Group.map (StarAlgHom.fst ℂ R ℂ)
        (K1Group.map (unitizationUnitalEquiv R).toStarAlgHom x))
  rw [← AddMonoidHom.comp_apply, ← K1Group.map_comp, ← AddMonoidHom.comp_apply,
    ← K1Group.map_comp, ← AddMonoidHom.comp_apply, ← K1Group.map_comp,
    ← AddMonoidHom.comp_apply, ← K1Group.map_comp]
  refine DFunLike.congr_fun (congrArg K1Group.map (StarAlgHom.ext fun y ↦ ?_)) x
  change (Unitization.starMap φ.toNonUnitalStarAlgHom y).snd +
      algebraMap ℂ S (Unitization.starMap φ.toNonUnitalStarAlgHom y).fst =
    φ (y.snd + algebraMap ℂ R y.fst)
  simp only [Unitization.starMap_apply, Unitization.algebraMap_eq_inl,
    Unitization.snd_add, Unitization.snd_inl, zero_add, Unitization.snd_inr,
    Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero, map_add,
    AlgHomClass.commutes]
  rfl

end Functoriality

end NK1

/-! ### Normalization and Unitary Equivalence in Unitizations -/

section Normalization

/-- Standard block-diagonal scalar projection $\mathrm{diag}(1_k, 0_{n - k})$ in
$\mathrm{M}_n(R)$ over a unital ring $R$. -/
def stdScalarProj (R : Type*) [Semiring R] (n k : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < k then (1 : R) else 0

/-- Entry formula for the standard scalar projection `stdScalarProj R n k`. -/
lemma stdScalarProj_apply (R : Type*) [Semiring R] (n k : ℕ) (i j : Fin n) :
    stdScalarProj R n k i j =
      if i = j then (if (i : ℕ) < k then (1 : R) else 0) else 0 := by
  simp [stdScalarProj, Matrix.diagonal_apply]

/-- The standard scalar projection `stdScalarProj R n k` is a star projection. -/
lemma isStarProjection_stdScalarProj (R : Type*) [Semiring R] [StarRing R] (n k : ℕ) :
    IsStarProjection (stdScalarProj R n k) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, stdScalarProj, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; split_ifs <;> simp
  · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, stdScalarProj, Matrix.diagonal_conjTranspose]
    congr 1; funext i; simp only [Pi.star_apply]; split_ifs <;> simp

/-- Unital ring homomorphisms preserve `stdScalarProj`. -/
lemma map_stdScalarProj {R S : Type*} [Semiring R] [Semiring S] {F : Type*} [FunLike F R S]
    [RingHomClass F R S] (φ : F) (n k : ℕ) :
    (stdScalarProj R n k).map φ = stdScalarProj S n k := by
  ext i j
  simp only [Matrix.map_apply, stdScalarProj, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; split_ifs <;> simp
  · simp [hij]

/-- The block-diagonal matrix $\mathrm{diag}(1_n, 0_n)$ equals `stdScalarProj R (n + n) n`. -/
lemma stdScalarProj_add_finBlockDiag (R : Type*) [Semiring R] (n : ℕ) :
    Matrix.finBlockDiag (1 : Matrix (Fin n) (Fin n) R) (0 : Matrix (Fin n) (Fin n) R) =
      stdScalarProj R (n + n) n := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
  · rw [Matrix.finBlockDiag_castAdd_castAdd]
    simp only [stdScalarProj, Matrix.diagonal_apply, Matrix.one_apply, Fin.castAdd_inj,
      Fin.val_castAdd, i₁.2, ↓reduceIte]
  · rw [Matrix.finBlockDiag_castAdd_natAdd]
    have hne : Fin.castAdd n i₁ ≠ Fin.natAdd n j₂ := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    rw [stdScalarProj, Matrix.diagonal_apply_ne _ hne]
  · rw [Matrix.finBlockDiag_natAdd_castAdd]
    have hne : Fin.natAdd n i₂ ≠ Fin.castAdd n j₁ := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    rw [stdScalarProj, Matrix.diagonal_apply_ne _ hne]
  · rw [Matrix.finBlockDiag_natAdd_natAdd]
    have hge : ¬ (n + (i₂ : ℕ) < n) := by omega
    by_cases h : i₂ = j₂
    · subst h
      rw [stdScalarProj, Matrix.diagonal_apply_eq, Fin.val_natAdd, ite_eq_right hge]
      rfl
    · have hne : Fin.natAdd n i₂ ≠ Fin.natAdd n j₂ := by
        intro heq; apply h; ext
        have := congrArg Fin.val heq; simp only [Fin.val_natAdd] at this; omega
      rw [stdScalarProj, Matrix.diagonal_apply_ne _ hne]
      rfl

/-- Every complex matrix projection $r \in \mathrm{M}_n(\mathbb{C})$ of trace $k \le n$ is
unitarily equivalent in $\mathrm{M}_n(\mathbb{C})$ to `stdScalarProj ℂ n k`. -/
lemma exists_unitary_conj_eq_stdScalarProj_complex {n k : ℕ}
    (r : Matrix (Fin n) (Fin n) ℂ) (hr : IsStarProjection r)
    (htr : r.trace = (k : ℂ)) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Uᴴ * r * U = stdScalarProj ℂ n k := by
  obtain ⟨r₁, W₁, hr₁_le, hW₁l, hW₁r, htr₁⟩ :=
    StarProjection.exists_isometry_decomp_of_isStarProjection_complex r hr
  have hk_eq : r₁ = k := by exact_mod_cast (htr₁.symm.trans htr)
  subst hk_eq
  have hr_compl : IsStarProjection (1 - r) := hr.one_sub
  obtain ⟨r₂, W₂, _, hW₂l, hW₂r, htr₂⟩ :=
    StarProjection.exists_isometry_decomp_of_isStarProjection_complex (1 - r) hr_compl
  have hr₂_eq : r₁ + r₂ = n := by
    have hsum : (r₁ : ℂ) + (r₂ : ℂ) = (n : ℂ) := by
      rw [← htr₁, ← htr₂, ← Matrix.trace_add, add_sub_cancel, Matrix.trace_one, Fintype.card_fin]
    exact_mod_cast hsum
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦
    if hj : (j : ℕ) < r₁ then W₁ i ⟨j, hj⟩
    else W₂ i ⟨j - r₁, by omega⟩
  have hW₁W₂ : W₁ᴴ * W₂ = 0 := by
    have hprod : (W₁ᴴ * W₂)ᴴ * (W₁ᴴ * W₂) = 0 := by
      calc (W₁ᴴ * W₂)ᴴ * (W₁ᴴ * W₂)
          = W₂ᴴ * (W₁ * W₁ᴴ) * W₂ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = W₂ᴴ * r * W₂ := by rw [hW₁r]
        _ = W₂ᴴ * (1 - (1 - r)) * W₂ := by simp
        _ = W₂ᴴ * W₂ - W₂ᴴ * (1 - r) * W₂ := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
        _ = W₂ᴴ * W₂ - W₂ᴴ * (W₂ * W₂ᴴ) * W₂ := by rw [hW₂r]
        _ = 1 - (W₂ᴴ * W₂) * (W₂ᴴ * W₂) := by simp [Matrix.mul_assoc, hW₂l]
        _ = 0 := by rw [hW₂l, mul_one, sub_self]
    ext a b
    have hdiag : ((W₁ᴴ * W₂)ᴴ * (W₁ᴴ * W₂)) b b = 0 := by rw [hprod]; rfl
    rw [Matrix.mul_apply] at hdiag
    have hsum0 : ∑ i : Fin r₁, ‖(W₁ᴴ * W₂) i b‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re hdiag
      simp only [Complex.zero_re, Matrix.conjTranspose_apply] at hre
      rw [← hre, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 a
      (Finset.mem_univ a)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha0)
  have hW₂W₁ : W₂ᴴ * W₁ = 0 := by
    have h := congrArg Matrix.conjTranspose hW₁W₂
    simpa [Matrix.conjTranspose_mul] using h
  have hUl : Uᴴ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : (i : ℕ) < r₁ <;> by_cases hj : (j : ℕ) < r₁
    · have := congrFun (congrFun hW₁l ⟨i, hi⟩) ⟨j, hj⟩
      simpa [U, hi, hj, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using this
    · have := congrFun (congrFun hW₁W₂ ⟨i, hi⟩) ⟨j - r₁, by omega⟩
      have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simpa [U, hi, hj, hne, Matrix.mul_apply] using this
    · have := congrFun (congrFun hW₂W₁ ⟨i - r₁, by omega⟩) ⟨j, hj⟩
      have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      simpa [U, hi, hj, hne, Matrix.mul_apply] using this
    · have := congrFun (congrFun hW₂l ⟨i - r₁, by omega⟩) ⟨j - r₁, by omega⟩
      have hiff : (⟨(i : ℕ) - r₁, by omega⟩ : Fin r₂) = ⟨(j : ℕ) - r₁, by omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]; omega
      simpa [U, hi, hj, hiff, Matrix.mul_apply, Matrix.one_apply] using this
  have hUr : U * Uᴴ = 1 := by
    have hr12 : r + (1 - r) = 1 := add_sub_cancel r 1
    rw [← hr12, ← hW₂r, ← hW₁r]
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    let e : Fin (r₁ + r₂) ≃ Fin n := finCongr hr₂_eq
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [U, e, Matrix.conjTranspose_apply]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hy : ¬ ((e (Fin.natAdd r₁ y) : ℕ) < r₁) := by simp [e]
      have hsub : (e (Fin.natAdd r₁ y) : ℕ) - r₁ = y := by simp [e]
      simp [U, hy, hsub, Matrix.conjTranspose_apply]
  have hconj : U * stdScalarProj ℂ n r₁ * Uᴴ = r := by
    rw [← hW₁r]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have h1 : ∀ x : Fin n, (U * stdScalarProj ℂ n r₁) i x =
        if hx : (x : ℕ) < r₁ then W₁ i ⟨x, hx⟩ else 0 := fun x ↦ by
      rw [stdScalarProj, Matrix.mul_diagonal]
      by_cases hx : (x : ℕ) < r₁ <;> simp [U, hx]
    simp_rw [h1]
    let e : Fin (r₁ + r₂) ≃ Fin n := finCongr hr₂_eq
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    have hsecond : ∑ y : Fin r₂,
        (if hx : ((e (Fin.natAdd r₁ y) : Fin n) : ℕ) < r₁ then W₁ i ⟨_, hx⟩ else 0) *
          Uᴴ (e (Fin.natAdd r₁ y)) j = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hy : ¬ ((e (Fin.natAdd r₁ y) : ℕ) < r₁) := by simp [e]
      simp [hy]
    rw [hsecond, add_zero]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [U, e, Matrix.conjTranspose_apply]
  refine ⟨U, hUl, hUr, ?_⟩
  calc Uᴴ * r * U = Uᴴ * (U * stdScalarProj ℂ n r₁ * Uᴴ) * U := by rw [hconj]
    _ = (Uᴴ * U) * stdScalarProj ℂ n r₁ * (Uᴴ * U) := by simp [Matrix.mul_assoc]
    _ = stdScalarProj ℂ n r₁ := by rw [hUl, one_mul, mul_one]

/-- Every element of `NK0 A` has a standard normalized representative
`[p] - [stdScalarProj (Unitization ℂ A) (2 * n) n]` with scalar part `stdScalarProj ℂ (2 * n) n`. -/
theorem exists_normalized_nk0 {A : Type*} [NonUnitalCStarAlgebra A] (g : NK0 A) :
    ∃ (n : ℕ) (p : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A))
      (hp : IsStarProjection p),
      p.map (unitizationFstHom A) = stdScalarProj ℂ (n + n) n ∧
      g.1 = StarProjection.k0OfProj p hp -
        StarProjection.k0OfProj (stdScalarProj (Unitization ℂ A) (n + n) n)
          (isStarProjection_stdScalarProj _ _ _) := by
  obtain ⟨n, p₀, q₀, hp₀, hq₀, hg⟩ := StarProjection.exists_eq_k0OfProj_sub_k0OfProj g.1
  let q' := (1 : Matrix (Fin n) (Fin n) (Unitization ℂ A)) - q₀
  have hq' : IsStarProjection q' := hq₀.one_sub
  let p₁ := Matrix.finBlockDiag p₀ q'
  have hp₁ : IsStarProjection p₁ :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp₀ hq'
  have hg₁ : g.1 = StarProjection.k0OfProj p₁ hp₁ -
      StarProjection.k0OfProj (stdScalarProj (Unitization ℂ A) (n + n) n)
        (isStarProjection_stdScalarProj _ _ _) := by
    have hsum_p : StarProjection.k0OfProj p₁ hp₁ =
        StarProjection.k0OfProj p₀ hp₀ + StarProjection.k0OfProj q' hq' := by
      change StarProjection.toOrderedK0
          (StarProjection.ProjectionMonoid.ofProj p₀ hp₀ +
            StarProjection.ProjectionMonoid.ofProj q' hq') = _
      rw [map_add]; rfl
    have hsum_q : StarProjection.k0OfProj q₀ hq₀ + StarProjection.k0OfProj q' hq' =
        StarProjection.k0OfProj (1 : Matrix (Fin n) (Fin n) (Unitization ℂ A)) (.one _) := by
      have hmul : q₀ * q' = 0 := by
        dsimp [q']; rw [mul_sub, mul_one, hq₀.1.eq, sub_self]
      rw [← StarProjection.k0OfProj_add_of_mul_eq_zero hq₀ hq' hmul]
      exact k0OfProj_eq_of_eq _ (.one _) (add_sub_cancel q₀ 1)
    have hstd : StarProjection.k0OfProj (stdScalarProj (Unitization ℂ A) (n + n) n)
        (isStarProjection_stdScalarProj _ _ _) =
        StarProjection.k0OfProj (1 : Matrix (Fin n) (Fin n) (Unitization ℂ A)) (.one _) := by
      have heq := k0OfProj_eq_of_eq (isStarProjection_stdScalarProj (Unitization ℂ A) (n + n) n)
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag (.one _) (.zero _))
        (stdScalarProj_add_finBlockDiag (Unitization ℂ A) n).symm
      rw [heq]
      change StarProjection.toOrderedK0
          (StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin n) (Fin n) _) (.one _) +
            StarProjection.ProjectionMonoid.ofProj (0 : Matrix (Fin n) (Fin n) _) (.zero _)) = _
      rw [StarProjection.ProjectionMonoid.ofProj_zero, add_zero]; rfl
    rw [hsum_p, hstd, ← hsum_q, hg]; abel
  have hfst_eq : StarProjection.k0OfProj (p₁.map (unitizationFstHom A))
      (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hp₁) =
      StarProjection.k0OfProj (stdScalarProj ℂ (n + n) n)
        (isStarProjection_stdScalarProj _ _ _) := by
    have h0 : StarProjection.OrderedK0.map (unitizationFstHom A) g.1 = 0 := g.2
    rw [hg₁, map_sub, StarProjection.OrderedK0.map_k0OfProj,
      StarProjection.OrderedK0.map_k0OfProj] at h0
    have h2 : StarProjection.k0OfProj
        ((stdScalarProj (Unitization ℂ A) (n + n) n).map (unitizationFstHom A))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix _
          (isStarProjection_stdScalarProj _ _ _)) =
        StarProjection.k0OfProj (stdScalarProj ℂ (n + n) n)
          (isStarProjection_stdScalarProj _ _ _) :=
      k0OfProj_eq_of_eq _ _ (map_stdScalarProj (unitizationFstHom A) (n + n) n)
    rw [h2] at h0
    exact sub_eq_zero.mp h0
  have htr : (p₁.map (unitizationFstHom A)).trace = (n : ℂ) := by
    let eC := StarProjection.orderedK0EquivIntOfEquivNat
      StarProjection.projectionMonoidComplexEquivNat
    have heq := congrArg eC hfst_eq
    have hp₁_fst_proj : IsStarProjection (p₁.map (unitizationFstHom A)) :=
      StarProjection.MatrixProjection.isStarProjection_map_matrix _ hp₁
    obtain ⟨r, _, htr_r, hproj_r⟩ := StarProjection.exists_nat_trace_and_ofProj_eq_nsmul_complex
      (p₁.map (unitizationFstHom A)) hp₁_fst_proj
    have hstd_tr : (stdScalarProj ℂ (n + n) n).trace = (n : ℂ) := by
      rw [Matrix.trace, stdScalarProj]
      simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq]
      rw [Fin.sum_univ_add]
      have h1 : ∑ i : Fin n, (if ((Fin.castAdd n i : Fin (n + n)) : ℕ) < n then (1 : ℂ) else 0) =
          (n : ℂ) := by
        have : ∀ i : Fin n, (if ((Fin.castAdd n i : Fin (n + n)) : ℕ) < n then (1 : ℂ) else 0) =
            1 := fun i ↦ by simp [i.2]
        simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have h2 : ∑ i : Fin n, (if ((Fin.natAdd n i : Fin (n + n)) : ℕ) < n then (1 : ℂ) else 0) =
          0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp
      rw [h1, h2, add_zero]
    obtain ⟨r', _, htr_r', hproj_r'⟩ := StarProjection.exists_nat_trace_and_ofProj_eq_nsmul_complex
      (stdScalarProj ℂ (n + n) n) (isStarProjection_stdScalarProj _ _ _)
    have hr'_eq : r' = n := by exact_mod_cast (htr_r'.symm.trans hstd_tr)
    have hr_eq : r = r' := by
      have h1 : eC (StarProjection.k0OfProj (p₁.map (unitizationFstHom A)) hp₁_fst_proj) =
          (r : ℤ) := by
        change eC (StarProjection.toOrderedK0 _) = (r : ℤ)
        rw [hproj_r, StarProjection.orderedK0EquivIntOfEquivNat_toOrderedK0, map_nsmul,
          StarProjection.projectionMonoidComplexEquivNat_unitClass, smul_eq_mul, mul_one]
      have h2 : eC (StarProjection.k0OfProj (stdScalarProj ℂ (n + n) n)
          (isStarProjection_stdScalarProj _ _ _)) = (r' : ℤ) := by
        change eC (StarProjection.toOrderedK0 _) = (r' : ℤ)
        rw [hproj_r', StarProjection.orderedK0EquivIntOfEquivNat_toOrderedK0, map_nsmul,
          StarProjection.projectionMonoidComplexEquivNat_unitClass, smul_eq_mul, mul_one]
      rw [h1, h2] at heq
      exact_mod_cast heq
    rw [htr_r, hr_eq, hr'_eq]
  obtain ⟨U, hUl, hUr, hUconj⟩ := exists_unitary_conj_eq_stdScalarProj_complex
    (p₁.map (unitizationFstHom A))
    (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hp₁) htr
  let Ua : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A) :=
    U.map (unitizationInlHom A)
  have hUa_star : Uaᴴ = Uᴴ.map (unitizationInlHom A) :=
    (Matrix.conjTranspose_map (unitizationInlHom A) (map_star _)).symm
  have hUal : Uaᴴ * Ua = 1 := by
    rw [hUa_star]; dsimp [Ua]; rw [← Matrix.map_mul, hUl]
    exact Matrix.map_one (unitizationInlHom A) (map_zero _) (map_one _)
  have hUar : Ua * Uaᴴ = 1 := by
    rw [hUa_star]; dsimp [Ua]; rw [← Matrix.map_mul, hUr]
    exact Matrix.map_one (unitizationInlHom A) (map_zero _) (map_one _)
  let p := Uaᴴ * p₁ * Ua
  have hp₁_star : p₁ᴴ = p₁ := by
    rw [← Matrix.star_eq_conjTranspose]; exact hp₁.2.star_eq
  have hp : IsStarProjection p := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem]
      dsimp [p]
      calc Uaᴴ * p₁ * Ua * (Uaᴴ * p₁ * Ua)
          = Uaᴴ * p₁ * (Ua * Uaᴴ) * p₁ * Ua := by simp [Matrix.mul_assoc]
        _ = Uaᴴ * (p₁ * p₁) * Ua := by rw [hUar, mul_one]; simp [Matrix.mul_assoc]
        _ = Uaᴴ * p₁ * Ua := by rw [hp₁.1.eq]
    · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
      dsimp [p]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hp₁_star, Matrix.mul_assoc]
  have hp_mvn : StarProjection.MurrayVonNeumannEquiv p₁ p := by
    refine ⟨Uaᴴ * p₁, ?_, ?_⟩
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hp₁_star,
        Matrix.mul_assoc, ← Matrix.mul_assoc Ua, hUar, one_mul, hp₁.1.eq]
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hp₁_star,
        ← Matrix.mul_assoc, Matrix.mul_assoc Uaᴴ p₁ p₁, hp₁.1.eq]
  have hp_fst : p.map (unitizationFstHom A) = stdScalarProj ℂ (n + n) n := by
    dsimp [p]
    rw [Matrix.map_mul, Matrix.map_mul, hUa_star]
    dsimp [Ua]
    rw [Matrix.map_map, Matrix.map_map]
    have hcomp : (unitizationFstHom A : Unitization ℂ A → ℂ) ∘ (unitizationInlHom A) = id := by
      funext c; simp
    rw [hcomp, Matrix.map_id, Matrix.map_id, hUconj]
  refine ⟨n, p, hp, hp_fst, ?_⟩
  rw [hg₁, StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv hp_mvn]

/-- Every element of `NK1 A` is represented by a matrix unitary with scalar part `1`. -/
theorem exists_normalized_nk1 {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (x : NK1 A) :
    ∃ (n : ℕ) (u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ A))),
      mapMatrixUnitary n (unitizationFstHom A) u = 1 ∧ x = k1OfUnitary u := by
  refine K1Group.ind (fun {n} u ↦ ?_) x
  let c : unitary (CStarMatrix (Fin n) (Fin n) ℂ) := mapMatrixUnitary n (unitizationFstHom A) u
  let cinv : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ A)) :=
    mapMatrixUnitary n (unitizationInlHom A) c⁻¹
  have hcinv_path : cinv ∈ Subgroup.pathComponentOne
      (unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ A))) :=
    mapMatrixUnitary_mem_pathComponentOne n (unitizationInlHom A)
      (unitary_mem_pathComponentOne_cstarMatrix_complex n c⁻¹)
  refine ⟨n, u * cinv, ?_, ?_⟩
  · rw [map_mul]
    have h2 : mapMatrixUnitary n (unitizationFstHom A) cinv = c⁻¹ := by
      ext i j
      change unitizationFstHom A (unitizationInlHom A (c⁻¹.1 i j)) = c⁻¹.1 i j
      simp
    rw [h2, mul_inv_cancel]
  · rw [k1OfUnitary_mul, k1OfUnitary_eq_zero_of_mem_pathComponentOne hcinv_path, add_zero]

/-- In a unital $C^*$-algebra $R$, Murray–von Neumann equivalence of $n \times n$ projections
implies unitary equivalence of $p \oplus 0_n$ and $q \oplus 0_n$ in $\mathrm{M}_{2n}(R)$. -/
lemma exists_unitary_finBlockDiag_zero_of_mvn {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {n : ℕ}
    {p q : Matrix (Fin n) (Fin n) R} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : StarProjection.MurrayVonNeumannEquiv p q) :
    ∃ u : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) R),
      CStarMatrix.ofMatrix.symm u.1 * Matrix.finBlockDiag p (0 : Matrix (Fin n) (Fin n) R) *
        (CStarMatrix.ofMatrix.symm u.1)ᴴ =
        Matrix.finBlockDiag q (0 : Matrix (Fin n) (Fin n) R) := by
  rcases h with ⟨v, hvp, hvq⟩
  let V : CStarMatrix (Fin n) (Fin n) R := CStarMatrix.ofMatrix v
  let P : CStarMatrix (Fin n) (Fin n) R := CStarMatrix.ofMatrix p
  let Q : CStarMatrix (Fin n) (Fin n) R := CStarMatrix.ofMatrix q
  have hVP : star V * V = P := by
    apply CStarMatrix.ofMatrix.symm.injective
    simpa [V, P, CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
      ← Matrix.star_eq_conjTranspose] using hvp
  have hVQ : V * star V = Q := by
    apply CStarMatrix.ofMatrix.symm.injective
    simpa [V, Q, CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
      ← Matrix.star_eq_conjTranspose] using hvq
  have hP_proj : IsStarProjection P :=
    hp.map (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := R))
  have hQ_proj : IsStarProjection Q :=
    hq.map (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := R))
  have hV_one_sub_P : V * (1 - P) = 0 := by
    have h0 : star (V * (1 - P)) * (V * (1 - P)) = 0 := by
      rw [star_mul, hP_proj.one_sub.2.star_eq, mul_assoc, ← mul_assoc (star V), hVP,
        mul_sub, mul_one, hP_proj.1.eq, sub_self, mul_zero]
    have hn : ‖V * (1 - P)‖ * ‖V * (1 - P)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hn)
  have hone_sub_Q_V : (1 - Q) * V = 0 := by
    have h0 : (1 - Q) * V * star ((1 - Q) * V) = 0 := by
      rw [star_mul, hQ_proj.one_sub.2.star_eq, ← mul_assoc ((1 - Q) * V), mul_assoc (1 - Q),
        hVQ, sub_mul, one_mul, hQ_proj.1.eq, sub_self, zero_mul]
    have hn : ‖(1 - Q) * V‖ * ‖(1 - Q) * V‖ = 0 := by
      rw [← CStarRing.norm_self_mul_star, h0, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hn)
  have hv_1p : v * (1 - p) = 0 := by
    have := congrArg (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := R)).symm hV_one_sub_P
    rw [map_mul, map_sub, map_one, map_zero] at this
    exact this
  have h1q_v : (1 - q) * v = 0 := by
    have := congrArg (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := R)).symm hone_sub_Q_V
    rw [map_mul, map_sub, map_one, map_zero] at this
    exact this
  have h1p_star : (1 - p)ᴴ = 1 - p := by
    rw [← Matrix.star_eq_conjTranspose]; exact hp.one_sub.2.star_eq
  have h1q_star : (1 - q)ᴴ = 1 - q := by
    rw [← Matrix.star_eq_conjTranspose]; exact hq.one_sub.2.star_eq
  have h1p_vs : (1 - p) * vᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hv_1p
    simpa [Matrix.conjTranspose_mul, h1p_star] using h
  have hvs_1q : vᴴ * (1 - q) = 0 := by
    have h := congrArg Matrix.conjTranspose h1q_v
    simpa [Matrix.conjTranspose_mul, h1q_star] using h
  have hvp' : vᴴ * v = p := by simpa [Matrix.star_eq_conjTranspose] using hvp
  have hvq' : v * vᴴ = q := by simpa [Matrix.star_eq_conjTranspose] using hvq
  let e := finSumFinEquiv (m := n) (n := n)
  let uMat : Matrix (Fin (n + n)) (Fin (n + n)) R :=
    (Matrix.fromBlocks v (1 - q) (1 - p) vᴴ).submatrix e.symm e.symm
  have hu_star : uMatᴴ = (Matrix.fromBlocks vᴴ (1 - p) (1 - q) v).submatrix e.symm e.symm := by
    dsimp [uMat]
    rw [Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_conjTranspose, h1p_star, h1q_star]
  have hmul_sub : ∀ (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R),
      M.submatrix e.symm e.symm * N.submatrix e.symm e.symm = (M * N).submatrix e.symm e.symm :=
    fun M N ↦ (Matrix.submatrix_mul M N e.symm e.symm e.symm e.symm.bijective).symm
  have hul : uMatᴴ * uMat = 1 := by
    rw [hu_star]; dsimp [uMat]
    rw [hmul_sub, Matrix.fromBlocks_multiply, hvp', hvq',
      hp.one_sub.1.eq, hq.one_sub.1.eq, hvs_1q, h1p_vs, h1q_v, hv_1p,
      add_sub_cancel, sub_add_cancel, add_zero, Matrix.fromBlocks_one]
    exact Matrix.submatrix_one_equiv e.symm
  have hur : uMat * uMatᴴ = 1 := by
    rw [hu_star]; dsimp [uMat]
    rw [hmul_sub, Matrix.fromBlocks_multiply, hvp', hvq',
      hp.one_sub.1.eq, hq.one_sub.1.eq, hvs_1q, h1p_vs, h1q_v, hv_1p,
      add_sub_cancel, sub_add_cancel, add_zero, Matrix.fromBlocks_one]
    exact Matrix.submatrix_one_equiv e.symm
  refine ⟨⟨CStarMatrix.ofMatrix uMat,
    ⟨by apply CStarMatrix.ofMatrix.symm.injective
        change uMatᴴ * uMat = 1; exact hul,
     by apply CStarMatrix.ofMatrix.symm.injective
        change uMat * uMatᴴ = 1; exact hur⟩⟩, ?_⟩
  change uMat * Matrix.finBlockDiag p 0 * uMatᴴ = Matrix.finBlockDiag q 0
  have hbd : ∀ (x : Matrix (Fin n) (Fin n) R),
      Matrix.finBlockDiag x (0 : Matrix (Fin n) (Fin n) R) =
        (Matrix.fromBlocks x 0 0 0).submatrix e.symm e.symm := fun x ↦ by
    ext i j
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd]; rfl
    · rw [Matrix.finBlockDiag_castAdd_natAdd, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]; rfl
    · rw [Matrix.finBlockDiag_natAdd_castAdd, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd]; rfl
    · rw [Matrix.finBlockDiag_natAdd_natAdd, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd]; rfl
  rw [hbd p, hbd q, hu_star]
  dsimp [uMat]
  rw [hmul_sub, hmul_sub, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have h1p_p : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp.1.eq, sub_self]
  have hvp_eq : v * p = v := by
    have := congrArg (· + v * p) hv_1p
    rw [mul_sub, mul_one, sub_add_cancel, zero_add] at this
    exact this.symm
  simp only [mul_zero, zero_mul, add_zero, h1p_p, hvp_eq, hvq', hv_1p]

/-- Two $n \times n$ projections in a unital $C^*$-algebra $R$ have equal $K_0$-classes iff
after adding a common identity block $1_k$ and zero-padding to size $2(n + k)$, they are
unitarily equivalent in $\mathrm{M}_{2(n + k)}(R)$. -/
theorem exists_unitary_stabilized_of_k0OfProj_eq {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {n : ℕ}
    {p q : Matrix (Fin n) (Fin n) R} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : StarProjection.k0OfProj p hp = StarProjection.k0OfProj q hq) :
    ∃ (k : ℕ) (u : unitary (CStarMatrix (Fin ((n + k) + (n + k)))
      (Fin ((n + k) + (n + k))) R)),
      let P := Matrix.finBlockDiag
        (Matrix.finBlockDiag p (1 : Matrix (Fin k) (Fin k) R))
        (0 : Matrix (Fin (n + k)) (Fin (n + k)) R)
      let Q := Matrix.finBlockDiag
        (Matrix.finBlockDiag q (1 : Matrix (Fin k) (Fin k) R))
        (0 : Matrix (Fin (n + k)) (Fin (n + k)) R)
      CStarMatrix.ofMatrix.symm u.1 * P * (CStarMatrix.ofMatrix.symm u.1)ᴴ = Q := by
  obtain ⟨z, hz⟩ := StarProjection.toOrderedK0_eq_toOrderedK0_iff.mp h
  refine StarProjection.ProjectionMonoid.ind (fun Z hzZ ↦ ?_) z hz
  let k := Z.size
  let Zc : StarProjection.MatrixProjection R :=
    StarProjection.MatrixProjection.mk (1 - Z.proj) Z.isStarProjection.one_sub
  have hZ_sum : StarProjection.ProjectionMonoid.mk Z + StarProjection.ProjectionMonoid.mk Zc =
      StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin k) (Fin k) R) (.one _) := by
    have hmul : Z.proj * (1 - Z.proj) = 0 := by
      rw [mul_sub, mul_one, Z.isStarProjection.1.eq, sub_self]
    change StarProjection.ProjectionMonoid.ofProj Z.proj Z.isStarProjection +
        StarProjection.ProjectionMonoid.ofProj (1 - Z.proj) Z.isStarProjection.one_sub = _
    rw [← StarProjection.ProjectionMonoid.ofProj_add_of_mul_eq_zero Z.isStarProjection
      Z.isStarProjection.one_sub hmul]
    exact ofProj_eq_of_eq _ (.one _) (add_sub_cancel Z.proj 1)
  have h1k : StarProjection.ProjectionMonoid.ofProj p hp +
        StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin k) (Fin k) R) (.one _) =
      StarProjection.ProjectionMonoid.ofProj q hq +
        StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin k) (Fin k) R) (.one _) := by
    rw [← hZ_sum, ← add_assoc, ← add_assoc, hzZ]
  have hst : StarProjection.StablyEquiv
      (StarProjection.MatrixProjection.mk (Matrix.finBlockDiag p (1 : Matrix (Fin k) (Fin k) R))
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp (.one _)))
      (StarProjection.MatrixProjection.mk (Matrix.finBlockDiag q (1 : Matrix (Fin k) (Fin k) R))
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hq (.one _))) :=
    StarProjection.ProjectionMonoid.ofProj_eq_ofProj_iff.mp h1k
  rcases hst with ⟨v, hvp, hvq⟩
  let v' : Matrix (Fin (n + k)) (Fin (n + k)) R := v
  have hmvn : StarProjection.MurrayVonNeumannEquiv
      (Matrix.finBlockDiag p (1 : Matrix (Fin k) (Fin k) R))
      (Matrix.finBlockDiag q (1 : Matrix (Fin k) (Fin k) R)) :=
    ⟨v', by change v'ᴴ * v' = _; exact hvp, by change v' * v'ᴴ = _; exact hvq⟩
  obtain ⟨u, hu⟩ := exists_unitary_finBlockDiag_zero_of_mvn
    (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp (.one _))
    (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hq (.one _))
    hmvn
  exact ⟨k, u, hu⟩

end Normalization

end CStarAlgebra
