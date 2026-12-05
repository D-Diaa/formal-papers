module

public import PaperLib.Algebra.CharP.Two
public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian
public import PaperLib.Geometry.Lie.ComplexProduct

/-!
# Para-Kähler and Hyper-Para-Kähler Lie Algebras: Core Structure Theory

Coordinate-free algebraic theory of para-Kähler and hyper-para-Kähler Lie algebras over a
commutative ring `R`, built on `ComplexProduct`, `LeftSymmetric`, `CharP.Two`, and
`CotangentLagrangian`:

1. **Fundamental form `Ω`, eigensubmodules, and restricted products**: `LinearMap.paraKahlerOmega`,
   `LinearMap.posEigenSubmodule`, `LinearMap.negEigenSubmodule`, `LinearMap.restrictMul`, and
   direct-sum decomposition `LinearMap.isCompl_posEigenSubmodule_negEigenSubmodule`.
2. **Para-Kähler Lie algebras, Properties (1)–(5), and Proposition 3.1**:
   `LinearMap.IsParaKahlerLieAlgebra`, vanishing `nijenhuisTorsion`, symplectic structure on
   `paraKahlerOmega g K`, eigenspace direct sum, `conn`-invariance, Lie subalgebras, `g`-isotropy,
   `Ω`-Lagrangian properties, comparison with any Chu product `a`, and left-symmetry of both
   eigenspaces.
3. **Dual eigenspace pairing and finite-dimensional para-complex structure**:
   `LinearMap.negEigenToDualPos`, `IsParaKahlerLieAlgebra.negEigenEquivDualPosOfFlat`,
   `IsParaKahlerLieAlgebra.negEigenEquivDualPos`, and
   `IsParaKahlerLieAlgebra.isParaComplexLieStructure`.
4. **Hyper-para-Kähler Lie algebras**: `LinearMap.IsHyperParaKahlerLieAlgebra`, inducing
   `IsComplexLieStructure`, `IsParaComplexLieStructure`, `IsComplexProductLieStructure`, and
   the companion para-Kähler structure `J ∘ₗ K`.

## Main declarations

- `LinearMap.paraKahlerOmega`, `LinearMap.posEigenSubmodule`, `LinearMap.negEigenSubmodule`,
  `LinearMap.restrictMul`, `LinearMap.isCompl_posEigenSubmodule_negEigenSubmodule`,
  `LinearMap.nondegenerate_paraKahlerOmega_of_skew`, `LinearMap.isAlt_paraKahlerOmega_of_skew`.
- `LinearMap.IsParaKahlerLieAlgebra`, `LinearMap.IsParaKahlerLieAlgebra.nijenhuisTorsion_eq_zero`,
  `LinearMap.IsParaKahlerLieAlgebra.isSymplecticLieAlgebra`,
  `LinearMap.IsParaKahlerLieAlgebra.isCompl_eigensubmodules`,
  `LinearMap.IsParaKahlerLieAlgebra.conn_mem_posEigenSubmodule`,
  `LinearMap.IsParaKahlerLieAlgebra.conn_mem_negEigenSubmodule`,
  `LinearMap.IsParaKahlerLieAlgebra.bracket_mem_posEigenSubmodule`,
  `LinearMap.IsParaKahlerLieAlgebra.bracket_mem_negEigenSubmodule`,
  `LinearMap.IsParaKahlerLieAlgebra.isIsotropic_metric_posEigenSubmodule`,
  `LinearMap.IsParaKahlerLieAlgebra.isIsotropic_metric_negEigenSubmodule`,
  `LinearMap.IsParaKahlerLieAlgebra.isLagrangian_paraKahlerOmega_posEigenSubmodule`,
  `LinearMap.IsParaKahlerLieAlgebra.isLagrangian_paraKahlerOmega_negEigenSubmodule`,
  `LinearMap.IsParaKahlerLieAlgebra.conn_eq_chuProduct_of_mem_pos`,
  `LinearMap.IsParaKahlerLieAlgebra.conn_eq_chuProduct_of_mem_neg`,
  `LinearMap.IsParaKahlerLieAlgebra.mulAssociator_conn_pos`,
  `LinearMap.IsParaKahlerLieAlgebra.mulAssociator_conn_neg`,
  `LinearMap.IsParaKahlerLieAlgebra.isLeftSymmetric_posEigen`,
  `LinearMap.IsParaKahlerLieAlgebra.isLeftSymmetric_negEigen`,
  `LinearMap.negEigenToDualPos`, `LinearMap.IsParaKahlerLieAlgebra.injective_negEigenToDualPos`,
  `LinearMap.IsParaKahlerLieAlgebra.negEigenEquivDualPosOfFlat`,
  `LinearMap.IsParaKahlerLieAlgebra.negEigenEquivDualPos`,
  `LinearMap.IsParaKahlerLieAlgebra.isParaComplexLieStructure`.
- `LinearMap.IsHyperParaKahlerLieAlgebra`,
  `LinearMap.IsHyperParaKahlerLieAlgebra.isComplexLieStructure`,
  `LinearMap.IsHyperParaKahlerLieAlgebra.isParaComplexLieStructure`,
  `LinearMap.IsHyperParaKahlerLieAlgebra.isComplexProductLieStructure`,
  `LinearMap.IsHyperParaKahlerLieAlgebra.isParaKahlerLieAlgebra_comp`.
-/

@[expose] public section

namespace LinearMap

private lemma two_nsmul_inj_of_inv {R M : Type*} [Ring R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] : Function.Injective (fun x : M ↦ (2 : ℕ) • x) :=
  fun a b hab ↦ by
    dsimp only at hab
    have hsub : (2 : ℕ) • (a - b) = 0 := by rw [smul_sub, hab, sub_self]
    rw [two_nsmul, add_eq_zero_iff_eq_neg] at hsub
    exact sub_eq_zero.mp (TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := R) hsub)

/-! ### 1. Fundamental Form, Eigensubmodules, and Restricted Multiplication -/

section SemiringOmega
variable {R G : Type*} [CommSemiring R] [AddCommMonoid G] [Module R G]

/-- The fundamental bilinear form `paraKahlerOmega g K` defined by `(u, v) ↦ g (K u) v`. -/
def paraKahlerOmega (g : LinearMap.BilinForm R G) (K : Module.End R G) :
    LinearMap.BilinForm R G :=
  g.compl₁₂ K LinearMap.id

/-- Definitional unfolding of `LinearMap.paraKahlerOmega`. -/
theorem paraKahlerOmega_def (g : LinearMap.BilinForm R G) (K : Module.End R G) :
    paraKahlerOmega g K = g.compl₁₂ K LinearMap.id := rfl

@[simp, grind =] theorem paraKahlerOmega_apply (g : LinearMap.BilinForm R G)
    (K : Module.End R G) (u v : G) : paraKahlerOmega g K u v = g (K u) v := rfl

@[simp, grind =] theorem paraKahlerOmega_zero_left (K : Module.End R G) :
    paraKahlerOmega (0 : LinearMap.BilinForm R G) K = 0 := by ext; simp

@[simp, grind =] theorem paraKahlerOmega_zero_right (g : LinearMap.BilinForm R G) :
    paraKahlerOmega g (0 : Module.End R G) = 0 := by ext; simp

@[simp, grind =] theorem paraKahlerOmega_id (g : LinearMap.BilinForm R G) :
    paraKahlerOmega g LinearMap.id = g := by ext; simp

/-- Restricting a closed `R`-bilinear multiplication `mul` to a submodule `S ≤ G`. -/
def restrictMul (mul : G →ₗ[R] G →ₗ[R] G) {S : Submodule R G}
    (hS : ∀ u ∈ S, ∀ v ∈ S, mul u v ∈ S) : S →ₗ[R] S →ₗ[R] S where
  toFun u :=
    { toFun := fun v ↦ ⟨mul u.1 v.1, hS u.1 u.2 v.1 v.2⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  map_add' _ _ := LinearMap.ext fun _ ↦ by ext; simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by ext; simp

/-- Definitional unfolding of `LinearMap.restrictMul`. -/
theorem restrictMul_def (mul : G →ₗ[R] G →ₗ[R] G) {S : Submodule R G}
    (hS : ∀ u ∈ S, ∀ v ∈ S, mul u v ∈ S) (u v : S) :
    restrictMul mul hS u v = ⟨mul u.1 v.1, hS u.1 u.2 v.1 v.2⟩ := rfl

@[simp, grind =] theorem restrictMul_coe_apply (mul : G →ₗ[R] G →ₗ[R] G) {S : Submodule R G}
    (hS : ∀ u ∈ S, ∀ v ∈ S, mul u v ∈ S) (u v : S) :
    ((restrictMul mul hS u v : S) : G) = mul u.1 v.1 := rfl
end SemiringOmega

section RingEigen
variable {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]

/-- The `+1`-eigensubmodule `ker (K - LinearMap.id)` of `K : Module.End R G`. -/
def posEigenSubmodule (K : Module.End R G) : Submodule R G := LinearMap.ker (K - LinearMap.id)

/-- The `-1`-eigensubmodule `ker (K + LinearMap.id)` of `K : Module.End R G`. -/
def negEigenSubmodule (K : Module.End R G) : Submodule R G := LinearMap.ker (K + LinearMap.id)

/-- Definitional unfolding of `LinearMap.posEigenSubmodule`. -/
theorem posEigenSubmodule_def (K : Module.End R G) :
    posEigenSubmodule K = LinearMap.ker (K - LinearMap.id) := rfl

/-- Definitional unfolding of `LinearMap.negEigenSubmodule`. -/
theorem negEigenSubmodule_def (K : Module.End R G) :
    negEigenSubmodule K = LinearMap.ker (K + LinearMap.id) := rfl

@[simp, grind =] theorem mem_posEigenSubmodule_iff {K : Module.End R G} {x : G} :
    x ∈ posEigenSubmodule K ↔ K x = x := by
  rw [posEigenSubmodule_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]

@[simp, grind =] theorem mem_negEigenSubmodule_iff {K : Module.End R G} {x : G} :
    x ∈ negEigenSubmodule K ↔ K x = -x := by
  rw [negEigenSubmodule_def, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]

/-- The `+1`-eigenspace of `-K` equals the `-1`-eigenspace of `K`. -/
theorem posEigenSubmodule_neg (K : Module.End R G) :
    posEigenSubmodule (-K) = negEigenSubmodule K := by
  ext x; simp [LinearMap.neg_apply, neg_eq_iff_eq_neg, eq_comm]

/-- Left-symmetry of `restrictMul` is equivalent to elementwise left-symmetry of `mul` on `S`. -/
theorem isLeftSymmetric_restrictMul_iff (mul : G →ₗ[R] G →ₗ[R] G) {S : Submodule R G}
    (hS : ∀ u ∈ S, ∀ v ∈ S, mul u v ∈ S) :
    IsLeftSymmetric (restrictMul mul hS) ↔
      ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, mulAssociator mul u v w = mulAssociator mul v u w := by
  rw [isLeftSymmetric_def]
  refine ⟨fun h u hu v hv w hw ↦ ?_, fun h u v w ↦ Subtype.ext ?_⟩
  · simpa [mulAssociator_apply] using congrArg Subtype.val (h ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩)
  · simpa [mulAssociator_apply] using h u.1 u.2 v.1 v.2 w.1 w.2

/-- When `2` is invertible in `R` and `K ∘ₗ K = id`, `posEigenSubmodule K` and
`negEigenSubmodule K` form complementary submodules of `G`. -/
theorem isCompl_posEigenSubmodule_negEigenSubmodule [Invertible (2 : R)] {K : Module.End R G}
    (hK2 : K ∘ₗ K = LinearMap.id) :
    IsCompl (posEigenSubmodule K) (negEigenSubmodule K) := by
  have hsq : K ^ 2 = 1 := by
    ext x
    simpa [sq, mul_apply_eq_comp] using LinearMap.congr_fun hK2 x
  change IsCompl (LinearMap.ker (K - 1)) (LinearMap.ker (K + 1))
  exact Module.End.isCompl_ker_sub_one_ker_add_one hsq

/-- For any involution `K` and nondegenerate `g`, `paraKahlerOmega g K` is nondegenerate. -/
theorem nondegenerate_paraKahlerOmega_of_skew {g : LinearMap.BilinForm R G}
    (hgnd : g.Nondegenerate) {K : Module.End R G} (hK2 : K ∘ₗ K = LinearMap.id) :
    (paraKahlerOmega g K).Nondegenerate := by
  have hKK : ∀ x : G, K (K x) = x := fun x ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hK2 x
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · have hKu : K u = 0 := hgnd.1 (K u) fun w ↦ by simpa [paraKahlerOmega_apply] using hu w
    simpa [hKK u] using congrArg K hKu
  · exact hgnd.2 v fun w ↦ by simpa [paraKahlerOmega_apply, hKK w] using hv (K w)

/-- For a symmetric `g`, `g`-skew `K`, and `2`-cancellative `R`, `paraKahlerOmega g K` is
alternating. -/
theorem isAlt_paraKahlerOmega_of_skew {g : LinearMap.BilinForm R G} (hg : g.IsSymm)
    {K : Module.End R G} (hskew : ∀ u v : G, g (K u) v + g u (K v) = 0)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) :
    (paraKahlerOmega g K).IsAlt := fun u ↦ h2 <| by
  dsimp only
  rw [smul_zero, two_nsmul, paraKahlerOmega_apply]
  have h := hskew u u
  rwa [hg.eq u (K u)] at h
end RingEigen

/-! ### 2. Para-Kähler Lie Algebras, Properties (1)–(5), and Proposition 3.1 -/

section ParaKahler
variable {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
variable (bracket : G →ₗ[R] G →ₗ[R] G) (g : LinearMap.BilinForm R G)
  (conn : G →ₗ[R] G →ₗ[R] G) (K : Module.End R G)

/-- A *para-Kähler Lie algebra* is a pseudo-Riemannian Lie algebra `(bracket, g)` with Levi-Civita
product `conn` and a parallel `g`-skew-symmetric involution `K` (`K ∘ₗ K = id`,
`g (K u) v + g u (K v) = 0`, and `conn u (K v) = K (conn u v)`). -/
def IsParaKahlerLieAlgebra : Prop :=
  IsPseudoRiemannianLieAlgebra bracket g ∧ IsLeviCivitaProduct bracket g conn ∧
    K ∘ₗ K = LinearMap.id ∧ (∀ u v : G, g (K u) v + g u (K v) = 0) ∧
    (∀ u v : G, conn u (K v) = K (conn u v))

/-- Definitional unfolding of `LinearMap.IsParaKahlerLieAlgebra`. -/
theorem isParaKahlerLieAlgebra_def :
    IsParaKahlerLieAlgebra bracket g conn K =
      (IsPseudoRiemannianLieAlgebra bracket g ∧ IsLeviCivitaProduct bracket g conn ∧
        K ∘ₗ K = LinearMap.id ∧ (∀ u v : G, g (K u) v + g u (K v) = 0) ∧
        (∀ u v : G, conn u (K v) = K (conn u v))) := rfl

/-- Equivalence unfolding of `LinearMap.IsParaKahlerLieAlgebra`. -/
theorem isParaKahlerLieAlgebra_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {g : LinearMap.BilinForm R G} {conn : G →ₗ[R] G →ₗ[R] G} {K : Module.End R G} :
    IsParaKahlerLieAlgebra bracket g conn K ↔
      IsPseudoRiemannianLieAlgebra bracket g ∧ IsLeviCivitaProduct bracket g conn ∧
        K ∘ₗ K = LinearMap.id ∧ (∀ u v : G, g (K u) v + g u (K v) = 0) ∧
        (∀ u v : G, conn u (K v) = K (conn u v)) := Iff.rfl

variable {bracket g conn K}

/-- Any torsion-free connection `conn` (`commBracket conn = bracket`) commuting with `A` on the
right forces vanishing Nijenhuis torsion `nijenhuisTorsion bracket A = 0`. -/
theorem nijenhuisTorsion_eq_zero_of_commBracket {A : Module.End R G}
    (htors : commBracket conn = bracket) (hcomm : ∀ u v : G, conn u (A v) = A (conn u v)) :
    nijenhuisTorsion bracket A = 0 := by
  ext u v
  have hbr : ∀ x y : G, bracket x y = conn x y - conn y x := fun x y ↦ by
    rw [← htors, commBracket_apply]
  simp only [nijenhuisTorsion_apply, LinearMap.zero_apply, hbr, map_sub, hcomm]
  abel

namespace IsParaKahlerLieAlgebra

theorem isLieBracket (h : IsParaKahlerLieAlgebra bracket g conn K) : IsLieBracket bracket := h.1.1

theorem isSymm (h : IsParaKahlerLieAlgebra bracket g conn K) : g.IsSymm := h.1.2.1

theorem nondegenerate (h : IsParaKahlerLieAlgebra bracket g conn K) : g.Nondegenerate := h.1.2.2

theorem comp_self (h : IsParaKahlerLieAlgebra bracket g conn K) : K ∘ₗ K = LinearMap.id := h.2.2.1

theorem apply_apply (h : IsParaKahlerLieAlgebra bracket g conn K) (u : G) : K (K u) = u := by
  simpa [LinearMap.comp_apply] using LinearMap.congr_fun h.comp_self u

theorem skew_metric (h : IsParaKahlerLieAlgebra bracket g conn K) (u v : G) :
    g (K u) v + g u (K v) = 0 := h.2.2.2.1 u v

theorem leftMul_comm (h : IsParaKahlerLieAlgebra bracket g conn K) (u v : G) :
    conn u (K v) = K (conn u v) := h.2.2.2.2 u v

/-- Involutive `R`-linear automorphism of `G` given by `K`. -/
def toLinearEquiv (h : IsParaKahlerLieAlgebra bracket g conn K) : G ≃ₗ[R] G where
  toLinearMap := K; invFun := K; left_inv := h.apply_apply; right_inv := h.apply_apply

@[simp, grind =] theorem toLinearEquiv_apply (h : IsParaKahlerLieAlgebra bracket g conn K)
    (u : G) : h.toLinearEquiv u = K u := rfl

@[simp, grind =] theorem toLinearEquiv_symm_apply (h : IsParaKahlerLieAlgebra bracket g conn K)
    (u : G) : h.toLinearEquiv.symm u = K u := rfl

/-- Negating `K` preserves `IsParaKahlerLieAlgebra`. -/
theorem neg (h : IsParaKahlerLieAlgebra bracket g conn K) :
    IsParaKahlerLieAlgebra bracket g conn (-K) := by
  refine ⟨h.1, h.2.1, ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · ext u; simp [h.apply_apply u]
  · simp only [LinearMap.neg_apply, map_neg]; linear_combination -h.skew_metric u v
  · simp only [LinearMap.neg_apply, map_neg, h.leftMul_comm u v]

/-- Under `2`-cancellativity on `R`, `conn` is torsion-free (`commBracket conn = bracket`). -/
theorem commBracket_eq (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) : commBracket conn = bracket :=
  ((isLeviCivitaProduct_iff_commBracket_and_skew h.isLieBracket.1 h.isSymm
      h.nondegenerate.1 h2 conn).mp h.2.1).1

/-- Under `2`-cancellativity on `R`, `g` is `conn`-invariant. -/
theorem isInvariantBilinForm_metric (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) : IsInvariantBilinForm conn g :=
  ((isLeviCivitaProduct_iff_commBracket_and_skew h.isLieBracket.1 h.isSymm
      h.nondegenerate.1 h2 conn).mp h.2.1).2

/-- Under `2`-cancellativity on `R`, `nijenhuisTorsion bracket K = 0`. -/
theorem nijenhuisTorsion_eq_zero (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) : nijenhuisTorsion bracket K = 0 :=
  nijenhuisTorsion_eq_zero_of_commBracket (h.commBracket_eq h2) h.leftMul_comm

/-- `paraKahlerOmega g K` is alternating when `R` is `2`-cancellative. -/
theorem isAlt_paraKahlerOmega (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) : (paraKahlerOmega g K).IsAlt :=
  isAlt_paraKahlerOmega_of_skew h.isSymm h.skew_metric h2

/-- `paraKahlerOmega g K` is nondegenerate over any commutative ring `R`. -/
theorem nondegenerate_paraKahlerOmega (h : IsParaKahlerLieAlgebra bracket g conn K) :
    (paraKahlerOmega g K).Nondegenerate :=
  nondegenerate_paraKahlerOmega_of_skew h.nondegenerate h.comp_self

/-- `paraKahlerOmega g K` is invariant under left multiplication by `conn`. -/
theorem isInvariantBilinForm_paraKahlerOmega (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) :
    IsInvariantBilinForm conn (paraKahlerOmega g K) := by
  intro u v w
  simp only [paraKahlerOmega_apply, ← h.leftMul_comm u v]
  exact h.isInvariantBilinForm_metric h2 u (K v) w

/-- `paraKahlerOmega g K` is a symplectic $2$-cocycle for `bracket`. -/
theorem isSymplecticCocycle_paraKahlerOmega (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) :
    IsSymplecticCocycle bracket (paraKahlerOmega g K) := by
  intro u v w
  have hbr : ∀ x y : G, bracket x y = conn x y - conn y x := fun x y ↦ by
    rw [← h.commBracket_eq h2, commBracket_apply]
  have ha := h.isAlt_paraKahlerOmega h2
  have hinv := h.isInvariantBilinForm_paraKahlerOmega h2
  simp only [cyclicSum_apply, hbr, map_sub, LinearMap.sub_apply]
  rw [← ha.neg_eq w (conn v u), ← ha.neg_eq u (conn w v), ← ha.neg_eq v (conn u w)]
  linear_combination hinv u v w + hinv v w u + hinv w u v

/-- `(bracket, paraKahlerOmega g K)` is a symplectic Lie algebra under `2`-cancellativity. -/
theorem isSymplecticLieAlgebra (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) :
    IsSymplecticLieAlgebra bracket (paraKahlerOmega g K) :=
  ⟨h.isLieBracket, h.isAlt_paraKahlerOmega h2, h.nondegenerate_paraKahlerOmega,
    h.isSymplecticCocycle_paraKahlerOmega h2⟩

/-- Under `2`-cancellativity on `R`, the `+1`- and `-1`-eigenspaces are disjoint. -/
theorem posEigenSubmodule_inf_negEigenSubmodule (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) :
    posEigenSubmodule K ⊓ negEigenSubmodule K = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hxpos, hxneg⟩
  rw [Submodule.mem_bot]
  refine h.nondegenerate.1 x fun y ↦ h2 ?_
  dsimp only
  have hpx : K x = x := mem_posEigenSubmodule_iff.mp hxpos
  have hnx : K x = -x := mem_negEigenSubmodule_iff.mp hxneg
  have h0 : x + x = 0 := by
    calc x + x = x + K x := by rw [hpx]
      _ = x + -x := by rw [hnx]
      _ = 0 := add_neg_cancel x
  rw [smul_zero, two_nsmul, ← LinearMap.add_apply, ← map_add, h0, map_zero, LinearMap.zero_apply]

/-- When `2` is invertible in `R`, `posEigenSubmodule K` and `negEigenSubmodule K` are
complementary submodules of `G`. -/
theorem isCompl_eigensubmodules [Invertible (2 : R)]
    (h : IsParaKahlerLieAlgebra bracket g conn K) :
    IsCompl (posEigenSubmodule K) (negEigenSubmodule K) :=
  isCompl_posEigenSubmodule_negEigenSubmodule h.comp_self

/-- `posEigenSubmodule K` is closed under left multiplication by any `u : G`. -/
theorem conn_mem_posEigenSubmodule (h : IsParaKahlerLieAlgebra bracket g conn K) (u : G)
    {v : G} (hv : v ∈ posEigenSubmodule K) : conn u v ∈ posEigenSubmodule K := by
  rw [mem_posEigenSubmodule_iff, ← h.leftMul_comm u v, mem_posEigenSubmodule_iff.mp hv]

/-- `negEigenSubmodule K` is closed under left multiplication by any `u : G`. -/
theorem conn_mem_negEigenSubmodule (h : IsParaKahlerLieAlgebra bracket g conn K) (u : G)
    {v : G} (hv : v ∈ negEigenSubmodule K) : conn u v ∈ negEigenSubmodule K := by
  rw [mem_negEigenSubmodule_iff, ← h.leftMul_comm u v, mem_negEigenSubmodule_iff.mp hv, map_neg]

/-- `posEigenSubmodule K` is closed under `bracket`. -/
theorem bracket_mem_posEigenSubmodule (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) {u v : G}
    (hu : u ∈ posEigenSubmodule K) (hv : v ∈ posEigenSubmodule K) :
    bracket u v ∈ posEigenSubmodule K := by
  rw [← h.commBracket_eq h2, commBracket_apply]
  exact Submodule.sub_mem _ (h.conn_mem_posEigenSubmodule u hv) (h.conn_mem_posEigenSubmodule v hu)

/-- `negEigenSubmodule K` is closed under `bracket`. -/
theorem bracket_mem_negEigenSubmodule (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) {u v : G}
    (hu : u ∈ negEigenSubmodule K) (hv : v ∈ negEigenSubmodule K) :
    bracket u v ∈ negEigenSubmodule K := by
  rw [← h.commBracket_eq h2, commBracket_apply]
  exact Submodule.sub_mem _ (h.conn_mem_negEigenSubmodule u hv) (h.conn_mem_negEigenSubmodule v hu)

/-- `posEigenSubmodule K` is `g`-isotropic. -/
theorem isIsotropic_metric_posEigenSubmodule (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) :
    PaperLib.LinearMap.BilinForm.IsIsotropic g (posEigenSubmodule K) := by
  rw [PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall]
  intro x hx y hy
  refine h2 ?_; dsimp only
  rw [smul_zero, two_nsmul]
  have hs := h.skew_metric x y
  rwa [mem_posEigenSubmodule_iff.mp hx, mem_posEigenSubmodule_iff.mp hy] at hs

/-- `negEigenSubmodule K` is `g`-isotropic. -/
theorem isIsotropic_metric_negEigenSubmodule (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) :
    PaperLib.LinearMap.BilinForm.IsIsotropic g (negEigenSubmodule K) := by
  rw [PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall]
  intro x hx y hy
  refine h2 ?_; dsimp only
  rw [smul_zero, two_nsmul]
  have hs := h.skew_metric x y
  rw [mem_negEigenSubmodule_iff.mp hx, mem_negEigenSubmodule_iff.mp hy, map_neg,
    LinearMap.neg_apply, map_neg, ← neg_add] at hs
  exact neg_eq_zero.mp hs

/-- `posEigenSubmodule K` is isotropic for `paraKahlerOmega g K`. -/
theorem isIsotropic_paraKahlerOmega_posEigenSubmodule
    (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) :
    PaperLib.LinearMap.BilinForm.IsIsotropic (paraKahlerOmega g K) (posEigenSubmodule K) := by
  rw [PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall]
  intro x hx y hy
  rw [paraKahlerOmega_apply, mem_posEigenSubmodule_iff.mp hx]
  exact PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mp
    (h.isIsotropic_metric_posEigenSubmodule h2) x hx y hy

/-- `negEigenSubmodule K` is isotropic for `paraKahlerOmega g K`. -/
theorem isIsotropic_paraKahlerOmega_negEigenSubmodule
    (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) :
    PaperLib.LinearMap.BilinForm.IsIsotropic (paraKahlerOmega g K) (negEigenSubmodule K) := by
  rw [PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall]
  intro x hx y hy
  rw [paraKahlerOmega_apply, mem_negEigenSubmodule_iff.mp hx, map_neg, LinearMap.neg_apply,
    neg_eq_zero]
  exact PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mp
    (h.isIsotropic_metric_negEigenSubmodule h2) x hx y hy

/-- When the eigenspaces span `G`, `posEigenSubmodule K` is Lagrangian for
`paraKahlerOmega g K`. -/
theorem isLagrangian_paraKahlerOmega_posEigenSubmodule_of_sup
    (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r))
    (hsup : posEigenSubmodule K ⊔ negEigenSubmodule K = ⊤) :
    PaperLib.LinearMap.BilinForm.IsLagrangian (paraKahlerOmega g K) (posEigenSubmodule K) := by
  rw [PaperLib.LinearMap.BilinForm.isLagrangian_iff_isIsotropic_and_isCoisotropic]
  refine ⟨h.isIsotropic_paraKahlerOmega_posEigenSubmodule h2, fun x hx ↦ ?_⟩
  rw [BilinForm.mem_orthogonal_iff] at hx
  rw [mem_posEigenSubmodule_iff]
  refine (eq_of_sub_eq_zero (h.nondegenerate.1 (x - K x) fun z ↦ ?_)).symm
  obtain ⟨zp, hzp, zn, hzn, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top (x := z))
  have hzp_eq : g (x - K x) zp = 0 := by
    have hxz : g zp x = 0 := by
      simpa [paraKahlerOmega_apply, mem_posEigenSubmodule_iff.mp hzp] using hx zp hzp
    rw [map_sub, LinearMap.sub_apply, sub_eq_add_neg,
      eq_neg_of_add_eq_zero_left (h.skew_metric x zp), neg_neg, mem_posEigenSubmodule_iff.mp hzp,
      h.isSymm.eq x zp, hxz, add_zero]
  have hzn_eq : g (x - K x) zn = 0 := by
    rw [map_sub, LinearMap.sub_apply, sub_eq_add_neg,
      eq_neg_of_add_eq_zero_left (h.skew_metric x zn), neg_neg, mem_negEigenSubmodule_iff.mp hzn,
      map_neg, add_neg_cancel]
  rw [map_add, hzp_eq, hzn_eq, add_zero]

/-- When the eigenspaces span `G`, `negEigenSubmodule K` is Lagrangian for
`paraKahlerOmega g K`. -/
theorem isLagrangian_paraKahlerOmega_negEigenSubmodule_of_sup
    (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r))
    (hsup : posEigenSubmodule K ⊔ negEigenSubmodule K = ⊤) :
    PaperLib.LinearMap.BilinForm.IsLagrangian (paraKahlerOmega g K) (negEigenSubmodule K) := by
  have hsup' : posEigenSubmodule (-K) ⊔ negEigenSubmodule (-K) = ⊤ := by
    have hneg : negEigenSubmodule (-K) = posEigenSubmodule K := by
      ext y; simp [LinearMap.neg_apply]
    rw [posEigenSubmodule_neg, hneg, sup_comm, hsup]
  have hlag := h.neg.isLagrangian_paraKahlerOmega_posEigenSubmodule_of_sup h2 hsup'
  have hneg_eq : paraKahlerOmega g (-K) = -paraKahlerOmega g K := by
    ext u v; simp [paraKahlerOmega_apply]
  have horth_neg :
      (-paraKahlerOmega g K).orthogonal (negEigenSubmodule K) =
        (paraKahlerOmega g K).orthogonal (negEigenSubmodule K) := by
    ext x
    simp [BilinForm.mem_orthogonal_iff]
  rw [posEigenSubmodule_neg, hneg_eq, PaperLib.LinearMap.BilinForm.isLagrangian_iff_orthogonal_eq,
    horth_neg] at hlag
  rwa [PaperLib.LinearMap.BilinForm.isLagrangian_iff_orthogonal_eq]

/-- When `2` is invertible, `posEigenSubmodule K` is Lagrangian for `paraKahlerOmega g K`. -/
theorem isLagrangian_paraKahlerOmega_posEigenSubmodule [Invertible (2 : R)]
    (h : IsParaKahlerLieAlgebra bracket g conn K) :
    PaperLib.LinearMap.BilinForm.IsLagrangian (paraKahlerOmega g K) (posEigenSubmodule K) :=
  h.isLagrangian_paraKahlerOmega_posEigenSubmodule_of_sup (two_nsmul_inj_of_inv (R := R))
    h.isCompl_eigensubmodules.sup_eq_top

/-- When `2` is invertible, `negEigenSubmodule K` is Lagrangian for `paraKahlerOmega g K`. -/
theorem isLagrangian_paraKahlerOmega_negEigenSubmodule [Invertible (2 : R)]
    (h : IsParaKahlerLieAlgebra bracket g conn K) :
    PaperLib.LinearMap.BilinForm.IsLagrangian (paraKahlerOmega g K) (negEigenSubmodule K) :=
  h.isLagrangian_paraKahlerOmega_negEigenSubmodule_of_sup (two_nsmul_inj_of_inv (R := R))
    h.isCompl_eigensubmodules.sup_eq_top

private theorem paraKahlerOmega_conn_pos (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) {u v : G}
    (hu : u ∈ posEigenSubmodule K) (hv : v ∈ posEigenSubmodule K) (w : G) :
    paraKahlerOmega g K (conn u v) w = -paraKahlerOmega g K v (bracket u w) := by
  have hiso := PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mp
    (h.isIsotropic_metric_posEigenSubmodule h2) v hv (conn w u) (h.conn_mem_posEigenSubmodule w hu)
  have hbr : bracket u w = conn u w - conn w u := by rw [← h.commBracket_eq h2, commBracket_apply]
  rw [paraKahlerOmega_apply, mem_posEigenSubmodule_iff.mp (h.conn_mem_posEigenSubmodule u hv),
    paraKahlerOmega_apply, mem_posEigenSubmodule_iff.mp hv, hbr, map_sub, neg_sub, hiso, zero_sub]
  exact eq_neg_of_add_eq_zero_left (h.isInvariantBilinForm_metric h2 u v w)

private theorem paraKahlerOmega_conn_neg (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) {α β : G}
    (hα : α ∈ negEigenSubmodule K) (hβ : β ∈ negEigenSubmodule K) (w : G) :
    paraKahlerOmega g K (conn α β) w = -paraKahlerOmega g K β (bracket α w) := by
  have hiso := PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mp
    (h.isIsotropic_metric_negEigenSubmodule h2) β hβ (conn w α)
    (h.conn_mem_negEigenSubmodule w hα)
  have hbr : bracket α w = conn α w - conn w α := by rw [← h.commBracket_eq h2, commBracket_apply]
  rw [paraKahlerOmega_apply, mem_negEigenSubmodule_iff.mp (h.conn_mem_negEigenSubmodule α hβ),
    map_neg, LinearMap.neg_apply, paraKahlerOmega_apply, mem_negEigenSubmodule_iff.mp hβ, map_neg,
    LinearMap.neg_apply, neg_neg, hbr, map_sub, hiso, sub_zero]
  exact (eq_neg_of_add_eq_zero_right (h.isInvariantBilinForm_metric h2 α β w)).symm

/-- For any Chu product `a` of `(bracket, paraKahlerOmega g K)`, the Levi-Civita product `conn`
agrees with `a` on `posEigenSubmodule K`. -/
theorem conn_eq_chuProduct_of_mem_pos (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) {a : G →ₗ[R] G →ₗ[R] G}
    (ha : IsChuProduct bracket (paraKahlerOmega g K) a)
    {u v : G} (hu : u ∈ posEigenSubmodule K) (hv : v ∈ posEigenSubmodule K) :
    conn u v = a u v := by
  refine sub_eq_zero.mp (h.nondegenerate_paraKahlerOmega.1 (conn u v - a u v) fun w ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, h.paraKahlerOmega_conn_pos h2 hu hv w, ha u v w, sub_self]

/-- For any Chu product `a` of `(bracket, paraKahlerOmega g K)`, the Levi-Civita product `conn`
agrees with `a` on `negEigenSubmodule K`. -/
theorem conn_eq_chuProduct_of_mem_neg (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) {a : G →ₗ[R] G →ₗ[R] G}
    (ha : IsChuProduct bracket (paraKahlerOmega g K) a)
    {α β : G} (hα : α ∈ negEigenSubmodule K) (hβ : β ∈ negEigenSubmodule K) :
    conn α β = a α β := by
  refine sub_eq_zero.mp (h.nondegenerate_paraKahlerOmega.1 (conn α β - a α β) fun w ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, h.paraKahlerOmega_conn_neg h2 hα hβ w, ha α β w, sub_self]

/-- The Levi-Civita product `conn` has symmetric associator on `posEigenSubmodule K`. -/
theorem mulAssociator_conn_pos (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) {u v w : G}
    (hu : u ∈ posEigenSubmodule K) (hv : v ∈ posEigenSubmodule K)
    (hw : w ∈ posEigenSubmodule K) :
    mulAssociator conn u v w = mulAssociator conn v u w := by
  refine sub_eq_zero.mp (h.nondegenerate_paraKahlerOmega.1
    (mulAssociator conn u v w - mulAssociator conn v u w) fun z ↦ ?_)
  rw [mulAssociator_sub_swap_eq_neg_algCurvature, map_neg, LinearMap.neg_apply, neg_eq_zero,
    algCurvature_apply]
  have hbr : bracket u v ∈ posEigenSubmodule K := h.bracket_mem_posEigenSubmodule h2 hu hv
  have huv : conn u v - conn v u = bracket u v := by
    rw [← h.commBracket_eq h2, commBracket_apply]
  rw [huv, map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply,
    h.paraKahlerOmega_conn_pos h2 hu (h.conn_mem_posEigenSubmodule v hw) z,
    h.paraKahlerOmega_conn_pos h2 hv hw (bracket u z),
    h.paraKahlerOmega_conn_pos h2 hv (h.conn_mem_posEigenSubmodule u hw) z,
    h.paraKahlerOmega_conn_pos h2 hu hw (bracket v z),
    h.paraKahlerOmega_conn_pos h2 hbr hw z]
  have hjac :
      bracket u (bracket v z) - bracket v (bracket u z) - bracket (bracket u v) z = 0 := by
    have hj := (isLieBracket_iff.mp h.isLieBracket).2 u v z
    rw [h.isLieBracket.skew u z, h.isLieBracket.skew (bracket u v) z, map_neg] at hj
    rw [← hj]; abel
  have hlin :
      paraKahlerOmega g K w (bracket u (bracket v z)) -
          paraKahlerOmega g K w (bracket v (bracket u z)) -
          paraKahlerOmega g K w (bracket (bracket u v) z) =
        paraKahlerOmega g K w
          (bracket u (bracket v z) - bracket v (bracket u z) - bracket (bracket u v) z) := by
    simp only [map_sub]
  have hzero :
      - -paraKahlerOmega g K w (bracket v (bracket u z)) -
          - -paraKahlerOmega g K w (bracket u (bracket v z)) -
          -paraKahlerOmega g K w (bracket (bracket u v) z) =
        -(paraKahlerOmega g K w (bracket u (bracket v z)) -
          paraKahlerOmega g K w (bracket v (bracket u z)) -
          paraKahlerOmega g K w (bracket (bracket u v) z)) := by abel
  rw [hzero, hlin, hjac, map_zero, neg_zero]

/-- The Levi-Civita product `conn` has symmetric associator on `negEigenSubmodule K`. -/
theorem mulAssociator_conn_neg (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) {α β γ : G}
    (hα : α ∈ negEigenSubmodule K) (hβ : β ∈ negEigenSubmodule K)
    (hγ : γ ∈ negEigenSubmodule K) :
    mulAssociator conn α β γ = mulAssociator conn β α γ :=
  h.neg.mulAssociator_conn_pos h2 (by rwa [posEigenSubmodule_neg])
    (by rwa [posEigenSubmodule_neg]) (by rwa [posEigenSubmodule_neg])

/-- The restriction of `conn` to `posEigenSubmodule K` is left-symmetric. -/
theorem isLeftSymmetric_posEigen (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) :
    IsLeftSymmetric (restrictMul conn (fun u _ _ hv ↦ h.conn_mem_posEigenSubmodule u hv)) :=
  (isLeftSymmetric_restrictMul_iff conn _).mpr fun _ hu _ hv _ hw ↦
    h.mulAssociator_conn_pos h2 hu hv hw

/-- The restriction of `conn` to `negEigenSubmodule K` is left-symmetric. -/
theorem isLeftSymmetric_negEigen (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) :
    IsLeftSymmetric (restrictMul conn (fun u _ _ hv ↦ h.conn_mem_negEigenSubmodule u hv)) :=
  (isLeftSymmetric_restrictMul_iff conn _).mpr fun _ hα _ hβ _ hγ ↦
    h.mulAssociator_conn_neg h2 hα hβ hγ
end IsParaKahlerLieAlgebra
end ParaKahler

/-! ### 3. Dual Eigenspace Pairing and Finite-Dimensional Para-Complex Structure -/

section EigenDual
variable {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]

/-- Canonical `R`-linear pairing `negEigenSubmodule K →ₗ[R] Module.Dual R (posEigenSubmodule K)`
sending `u ∈ G^{-1}` to `v ↦ g u v`. -/
def negEigenToDualPos (g : LinearMap.BilinForm R G) (K : Module.End R G) :
    negEigenSubmodule K →ₗ[R] Module.Dual R (posEigenSubmodule K) where
  toFun u :=
    { toFun := fun v ↦ g u.1 v.1
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

/-- Definitional unfolding of `LinearMap.negEigenToDualPos`. -/
theorem negEigenToDualPos_def (g : LinearMap.BilinForm R G) (K : Module.End R G)
    (u : negEigenSubmodule K) (v : posEigenSubmodule K) :
    negEigenToDualPos g K u v = g u.1 v.1 := rfl

@[simp, grind =] theorem negEigenToDualPos_apply_apply (g : LinearMap.BilinForm R G)
    (K : Module.End R G) (u : negEigenSubmodule K) (v : posEigenSubmodule K) :
    negEigenToDualPos g K u v = g u.1 v.1 := rfl

namespace IsParaKahlerLieAlgebra
variable {bracket : G →ₗ[R] G →ₗ[R] G} {g : LinearMap.BilinForm R G}
  {conn : G →ₗ[R] G →ₗ[R] G} {K : Module.End R G}

/-- When `posEigenSubmodule K ⊔ negEigenSubmodule K = ⊤` and `R` is `2`-cancellative,
`negEigenToDualPos g K` is injective. -/
theorem injective_negEigenToDualPos_of_sup (h : IsParaKahlerLieAlgebra bracket g conn K)
    (h2 : Function.Injective (fun r : R ↦ 2 • r))
    (hsup : posEigenSubmodule K ⊔ negEigenSubmodule K = ⊤) :
    Function.Injective (negEigenToDualPos g K) := by
  rw [injective_iff_map_eq_zero]
  intro u hu; ext
  refine h.nondegenerate.1 u.1 fun y ↦ ?_
  obtain ⟨yp, hyp, yn, hyn, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top (x := y))
  have hp : g u.1 yp = 0 := by
    simpa [negEigenToDualPos_apply_apply] using LinearMap.congr_fun hu ⟨yp, hyp⟩
  have hn : g u.1 yn = 0 :=
    PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mp
      (h.isIsotropic_metric_negEigenSubmodule h2) u.1 u.2 yn hyn
  rw [map_add, hp, hn, add_zero]

/-- When `2` is invertible in `R`, `negEigenToDualPos g K` is injective. -/
theorem injective_negEigenToDualPos [Invertible (2 : R)]
    (h : IsParaKahlerLieAlgebra bracket g conn K) :
    Function.Injective (negEigenToDualPos g K) :=
  h.injective_negEigenToDualPos_of_sup (two_nsmul_inj_of_inv (R := R))
    h.isCompl_eigensubmodules.sup_eq_top

/-- When `2` is invertible and `flatEquiv : G ≃ₗ[R] Module.Dual R G` represents `g`,
`negEigenToDualPos g K` promotes to an explicit `R`-linear isomorphism. -/
def negEigenEquivDualPosOfFlat [Invertible (2 : R)]
    (h : IsParaKahlerLieAlgebra bracket g conn K)
    (flatEquiv : G ≃ₗ[R] Module.Dual R G) (hflat : ∀ x y : G, flatEquiv x y = g x y) :
    negEigenSubmodule K ≃ₗ[R] Module.Dual R (posEigenSubmodule K) :=
  let pPos : G →ₗ[R] posEigenSubmodule K :=
    { toFun := fun x ↦ ⟨⅟(2 : R) • (x + K x), by
        rw [mem_posEigenSubmodule_iff, map_smul, map_add, h.apply_apply, add_comm]⟩
      map_add' x y := by
        apply Subtype.ext
        rw [Submodule.coe_add]
        change ⅟(2 : R) • (x + y + K (x + y)) = ⅟(2 : R) • (x + K x) + ⅟(2 : R) • (y + K y)
        rw [map_add, ← smul_add]
        congr 1; abel
      map_smul' r x := by
        apply Subtype.ext
        change ⅟(2 : R) • (r • x + K (r • x)) = r • (⅟(2 : R) • (x + K x))
        rw [map_smul, ← smul_add, smul_comm] }
  let invFun : Module.Dual R (posEigenSubmodule K) → negEigenSubmodule K := fun α ↦
    ⟨⅟(2 : R) • (flatEquiv.symm (α ∘ₗ pPos) - K (flatEquiv.symm (α ∘ₗ pPos))), by
      rw [mem_negEigenSubmodule_iff, map_smul, map_sub, h.apply_apply, ← smul_neg, neg_sub]⟩
  have hright : ∀ α, negEigenToDualPos g K (invFun α) = α := by
    intro α; ext ⟨v, hv⟩
    let w := flatEquiv.symm (α ∘ₗ pPos)
    have hpos : (pPos v : G) = v := by
      change ⅟(2 : R) • (v + K v) = v
      rw [mem_posEigenSubmodule_iff.mp hv, ← two_smul R v, smul_smul, invOf_mul_self, one_smul]
    have hw_split : (pPos w : G) + (invFun α : G) = w := by
      change ⅟(2 : R) • (w + K w) + ⅟(2 : R) • (w - K w) = w
      rw [← smul_add, add_add_sub_cancel, ← two_smul R w, smul_smul, invOf_mul_self, one_smul]
    have hiso : g (pPos w : G) v = 0 :=
      PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mp
        (h.isIsotropic_metric_posEigenSubmodule (two_nsmul_inj_of_inv (R := R))) _ (pPos w).2 v hv
    have hwv : g w v = α ⟨v, hv⟩ := by
      rw [← hflat w v, LinearEquiv.apply_symm_apply]
      change α (pPos v) = α ⟨v, hv⟩
      congr 1; exact Subtype.ext hpos
    have hsum : g (pPos w : G) v + g (invFun α : G) v = g w v := by
      rw [← LinearMap.add_apply, ← map_add, hw_split]
    rw [negEigenToDualPos_apply_apply]; rw [hiso, zero_add] at hsum; exact hsum.trans hwv
  { toLinearMap := negEigenToDualPos g K
    invFun := invFun
    left_inv := fun u ↦ h.injective_negEigenToDualPos (hright (negEigenToDualPos g K u))
    right_inv := hright }

@[simp] theorem negEigenEquivDualPosOfFlat_apply_apply [Invertible (2 : R)]
    (h : IsParaKahlerLieAlgebra bracket g conn K)
    (flatEquiv : G ≃ₗ[R] Module.Dual R G) (hflat : ∀ x y : G, flatEquiv x y = g x y)
    (u : negEigenSubmodule K) (v : posEigenSubmodule K) :
    h.negEigenEquivDualPosOfFlat flatEquiv hflat u v = g u.1 v.1 := rfl
end IsParaKahlerLieAlgebra
end EigenDual

section EigenDualFiniteDim
variable {F G : Type*} [Field F] [Invertible (2 : F)] [AddCommGroup G] [Module F G]
  [FiniteDimensional F G]

namespace IsParaKahlerLieAlgebra
variable {bracket : G →ₗ[F] G →ₗ[F] G} {g : LinearMap.BilinForm F G}
  {conn : G →ₗ[F] G →ₗ[F] G} {K : Module.End F G}

/-- Over a finite-dimensional vector space of characteristic `≠ 2`, `negEigenToDualPos g K`
induces a canonical isomorphism `negEigenSubmodule K ≃ₗ[F] Module.Dual F (posEigenSubmodule K)`. -/
noncomputable def negEigenEquivDualPos (h : IsParaKahlerLieAlgebra bracket g conn K) :
    negEigenSubmodule K ≃ₗ[F] Module.Dual F (posEigenSubmodule K) :=
  h.negEigenEquivDualPosOfFlat (g.toDual h.nondegenerate) (fun _ _ ↦ rfl)

/-- Over a finite-dimensional vector space of characteristic `≠ 2`, the `+1`- and
`-1`-eigenspaces have equal dimension. -/
theorem finrank_negEigen_eq_finrank_posEigen (h : IsParaKahlerLieAlgebra bracket g conn K) :
    Module.finrank F (negEigenSubmodule K) = Module.finrank F (posEigenSubmodule K) := by
  rw [h.negEigenEquivDualPos.finrank_eq, Subspace.dual_finrank_eq]

/-- In finite dimension over a field of characteristic `≠ 2`, every para-Kähler Lie algebra
carries `IsParaComplexLieStructure bracket K`. -/
theorem isParaComplexLieStructure (h : IsParaKahlerLieAlgebra bracket g conn K) :
    IsParaComplexLieStructure bracket K :=
  (isParaComplexLieStructure_iff_finrank bracket K).mpr
    ⟨h.comp_self, h.nijenhuisTorsion_eq_zero (two_nsmul_inj_of_inv (R := F)),
      h.finrank_negEigen_eq_finrank_posEigen⟩
end IsParaKahlerLieAlgebra
end EigenDualFiniteDim

/-! ### 4. Hyper-Para-Kähler Lie Algebras -/

section HyperParaKahler
variable {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
variable (bracket : G →ₗ[R] G →ₗ[R] G) (g : LinearMap.BilinForm R G)
  (conn : G →ₗ[R] G →ₗ[R] G) (K J : Module.End R G)

/-- A *hyper-para-Kähler Lie algebra* is a para-Kähler Lie algebra `(bracket, g, conn, K)`
equipped with a parallel `g`-skew complex endomorphism `J` anticommuting with `K`
(`J ∘ₗ J = -id`, `J ∘ₗ K = -(K ∘ₗ J)`). -/
def IsHyperParaKahlerLieAlgebra : Prop :=
  IsParaKahlerLieAlgebra bracket g conn K ∧ J ∘ₗ J = -LinearMap.id ∧
    J ∘ₗ K = -(K ∘ₗ J) ∧ (∀ u v : G, g (J u) v + g u (J v) = 0) ∧
    (∀ u v : G, conn u (J v) = J (conn u v))

/-- Definitional unfolding of `LinearMap.IsHyperParaKahlerLieAlgebra`. -/
theorem isHyperParaKahlerLieAlgebra_def :
    IsHyperParaKahlerLieAlgebra bracket g conn K J =
      (IsParaKahlerLieAlgebra bracket g conn K ∧ J ∘ₗ J = -LinearMap.id ∧
        J ∘ₗ K = -(K ∘ₗ J) ∧ (∀ u v : G, g (J u) v + g u (J v) = 0) ∧
        (∀ u v : G, conn u (J v) = J (conn u v))) := rfl

/-- Equivalence unfolding of `LinearMap.IsHyperParaKahlerLieAlgebra`. -/
theorem isHyperParaKahlerLieAlgebra_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {g : LinearMap.BilinForm R G} {conn : G →ₗ[R] G →ₗ[R] G} {K J : Module.End R G} :
    IsHyperParaKahlerLieAlgebra bracket g conn K J ↔
      IsParaKahlerLieAlgebra bracket g conn K ∧ J ∘ₗ J = -LinearMap.id ∧
        J ∘ₗ K = -(K ∘ₗ J) ∧ (∀ u v : G, g (J u) v + g u (J v) = 0) ∧
        (∀ u v : G, conn u (J v) = J (conn u v)) := Iff.rfl

variable {bracket g conn K J}

namespace IsHyperParaKahlerLieAlgebra
theorem isParaKahler (h : IsHyperParaKahlerLieAlgebra bracket g conn K J) :
    IsParaKahlerLieAlgebra bracket g conn K := h.1

theorem comp_J_self (h : IsHyperParaKahlerLieAlgebra bracket g conn K J) :
    J ∘ₗ J = -LinearMap.id := h.2.1

theorem apply_J_apply (h : IsHyperParaKahlerLieAlgebra bracket g conn K J) (u : G) :
    J (J u) = -u := by
  simpa [LinearMap.comp_apply] using LinearMap.congr_fun h.comp_J_self u

theorem J_comp_K (h : IsHyperParaKahlerLieAlgebra bracket g conn K J) :
    J ∘ₗ K = -(K ∘ₗ J) := h.2.2.1

theorem K_comp_J (h : IsHyperParaKahlerLieAlgebra bracket g conn K J) :
    K ∘ₗ J = -(J ∘ₗ K) := neg_eq_iff_eq_neg.mp h.J_comp_K.symm

theorem skew_J (h : IsHyperParaKahlerLieAlgebra bracket g conn K J) (u v : G) :
    g (J u) v + g u (J v) = 0 := h.2.2.2.1 u v

theorem leftMul_comm_J (h : IsHyperParaKahlerLieAlgebra bracket g conn K J) (u v : G) :
    conn u (J v) = J (conn u v) := h.2.2.2.2 u v

/-- Every hyper-para-Kähler Lie algebra over a `2`-cancellative ring induces a complex Lie
structure `IsComplexLieStructure bracket J`. -/
theorem isComplexLieStructure (h : IsHyperParaKahlerLieAlgebra bracket g conn K J)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) : IsComplexLieStructure bracket J :=
  ⟨h.comp_J_self,
    nijenhuisTorsion_eq_zero_of_commBracket (h.isParaKahler.commBracket_eq h2) h.leftMul_comm_J⟩

/-- Every hyper-para-Kähler Lie algebra over a `2`-cancellative ring induces a para-complex Lie
structure `IsParaComplexLieStructure bracket K` without finite-dimensionality. -/
theorem isParaComplexLieStructure (h : IsHyperParaKahlerLieAlgebra bracket g conn K J)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) : IsParaComplexLieStructure bracket K :=
  ⟨h.isParaKahler.comp_self, h.isParaKahler.nijenhuisTorsion_eq_zero h2,
    ⟨(eigenspaceEquivOfAnticomm h.comp_J_self h.K_comp_J).symm⟩⟩

/-- Every hyper-para-Kähler Lie algebra over a `2`-cancellative ring induces a complex-product Lie
structure `IsComplexProductLieStructure bracket J K`. -/
theorem isComplexProductLieStructure (h : IsHyperParaKahlerLieAlgebra bracket g conn K J)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) : IsComplexProductLieStructure bracket J K :=
  isComplexProductLieStructure_of_anticomm (h.isComplexLieStructure h2)
    h.isParaKahler.comp_self (h.isParaKahler.nijenhuisTorsion_eq_zero h2) h.K_comp_J

/-- Companion para-Kähler structure given by `J ∘ₗ K`. -/
theorem isParaKahlerLieAlgebra_comp (h : IsHyperParaKahlerLieAlgebra bracket g conn K J) :
    IsParaKahlerLieAlgebra bracket g conn (J ∘ₗ K) := by
  refine ⟨h.isParaKahler.1, h.isParaKahler.2.1,
    comp_comp_self_of_anticomm h.comp_J_self h.isParaKahler.comp_self h.K_comp_J,
    fun u v ↦ ?_, fun u v ↦ ?_⟩
  · simp only [LinearMap.comp_apply]
    have hJKu : J (K u) = -K (J u) := by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun h.J_comp_K u
    rw [hJKu, map_neg, LinearMap.neg_apply]
    linear_combination -h.isParaKahler.skew_metric (J u) v + h.skew_J u (K v)
  · simp only [LinearMap.comp_apply, h.isParaKahler.leftMul_comm u v, h.leftMul_comm_J u (K v)]
end IsHyperParaKahlerLieAlgebra
end HyperParaKahler

end LinearMap
