module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovTower.BrownRepresentability
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Loop-Shift Transfers, Tensor-Product Left Contraction, and Natural Cohomology Operations

This module develops three algebraic and categorical ingredients for external cohomology operations:

1. **Loop-Shift Graded Isomorphisms and Representability Transfer**: `IsLoopShiftIso` for a pair
   of mutually inverse graded additive group homomorphisms between $\pi$ and `iterLoopShift k H`
   ($(\Omega^k H)_i = H_{i+k}$), together with transfer of `IsEilenbergMacLaneGraded` from degree
   $m + k$ to degree $m$ (`IsLoopShiftIso.isEilenbergMacLaneGraded_of_target`) and transfer of
   additive and categorical Brown cohomology representability
   (`IsLoopShiftIso.isRepresentableCohomology`,
   `IsLoopShiftIso.isRepresentableCohomology_of_addEquiv`,
   `IsLoopShiftIso.isUniversalCohomologyClass`).
2. **Tensor-Product Left Contraction (Algebraic Künneth Slant Evaluation)**: `kunnethSlant` and
   `kunnethSlantLinear` on $M \otimes_R N$ via `TensorProduct.lid` and `TensorProduct.map`,
   universal pure-tensor characterizations (`eq_kunnethSlant_of_tmul_eq`, `eq_kunnethSlant_iff`,
   `eq_kunnethSlantLinear_iff`), naturality in the second tensor factor
   (`kunnethSlant_comp_map_id`, `kunnethSlant_map_id_apply`), and Kronecker dual-basis slice
   extraction (`kunnethSlant_sum_tmul_eq_smul`, `kunnethSlant_sum_tmul_eq_single`).
3. **Functorial Natural Cohomology Operations and Yoneda Classification**: for any contravariant
   cohomology functor `F : Cᵒᵖ ⥤ AddCommGrpCat` equipped with a universal cohomology class
   `IsUniversalCohomologyClass F K u` and any contravariant target functor `E : Cᵒᵖ ⥤ Type*`,
   evaluation at `u` determines every natural transformation `Γ : F ⋙ forget AddCommGrpCat ⟶ E`
   (`natTrans_app_eq_of_isUniversalCohomologyClass`, `natTrans_ext_of_isUniversalCohomologyClass`),
   yielding the Yoneda classification equivalence `natTransEquivOfIsUniversalCohomologyClass` via
   `universalExternalOperation`, functorial Künneth slant slicing (`tensorLeftFunctor`,
   `kunnethSlantNatTrans`, `natTrans_kunnethSlice_eq`), and additive representability uniqueness
   (`eq_of_rightInverse_pullback`, `eq_of_isRepresentableCohomology_pullback`).

## Main declarations

- `PaperLib.AlgebraicTopology.IsLoopShiftIso`,
  `PaperLib.AlgebraicTopology.IsLoopShiftIso.addEquiv`,
  `PaperLib.AlgebraicTopology.IsLoopShiftIso.isGradedBijective`,
  `PaperLib.AlgebraicTopology.IsLoopShiftIso.isEilenbergMacLaneGraded_of_target`,
  `PaperLib.AlgebraicTopology.IsLoopShiftIso.isRepresentableCohomology`,
  `PaperLib.AlgebraicTopology.IsLoopShiftIso.isRepresentableCohomology_of_addEquiv`,
  `PaperLib.AlgebraicTopology.IsLoopShiftIso.isUniversalCohomologyClass`:
  degree-shifted graded additive group isomorphisms and Eilenberg–Mac Lane / Brown
  representability transfer.
- `PaperLib.AlgebraicTopology.kunnethSlant`,
  `PaperLib.AlgebraicTopology.kunnethSlantLinear`,
  `PaperLib.AlgebraicTopology.eq_kunnethSlant_of_tmul_eq`,
  `PaperLib.AlgebraicTopology.kunnethSlant_comp_map_id`,
  `PaperLib.AlgebraicTopology.kunnethSlant_sum_tmul_eq_smul`,
  `PaperLib.AlgebraicTopology.kunnethSlant_sum_tmul_eq_single`:
  tensor-product left contraction / algebraic Künneth slant evaluation, naturality, and dual-basis
  slice extraction.
- `PaperLib.AlgebraicTopology.universalExternalOperation`,
  `PaperLib.AlgebraicTopology.natTrans_app_eq_of_isUniversalCohomologyClass`,
  `PaperLib.AlgebraicTopology.natTrans_ext_of_isUniversalCohomologyClass`,
  `PaperLib.AlgebraicTopology.natTransEquivOfIsUniversalCohomologyClass`,
  `PaperLib.AlgebraicTopology.tensorLeftFunctor`,
  `PaperLib.AlgebraicTopology.kunnethSlantNatTrans`,
  `PaperLib.AlgebraicTopology.natTrans_kunnethSlice_eq`,
  `PaperLib.AlgebraicTopology.eq_of_isRepresentableCohomology_pullback`:
  categorical natural transformations out of representable cohomology functors, Yoneda
  classification, functorial Künneth slant slicing, and additive pullback uniqueness.
-/

public section

namespace PaperLib.AlgebraicTopology

open CategoryTheory Opposite
open scoped TensorProduct

section LoopShiftTransfers

/-- A pair of graded additive group homomorphisms $\gamma_i : \pi_i \to H_{i+k}$ and
$\gamma_i^{-1} : H_{i+k} \to \pi_i$ is a $k$-shifted graded additive isomorphism between $\pi$ and
`iterLoopShift k H` if $\gamma_i^{-1} \circ \gamma_i = \mathrm{id}_{\pi_i}$ and
$\gamma_i \circ \gamma_i^{-1} = \mathrm{id}_{H_{i+k}}$ for all $i \in \mathbb{N}$. -/
@[expose]
def IsLoopShiftIso {π H : ℕ → Type*} [∀ i, AddCommGroup (π i)] [∀ m, AddCommGroup (H m)]
    (k : ℕ) (γ : ∀ i, π i →+ H (i + k)) (γInv : ∀ i, H (i + k) →+ π i) : Prop :=
  ∀ i : ℕ, (γInv i).comp (γ i) = AddMonoidHom.id (π i) ∧
    (γ i).comp (γInv i) = AddMonoidHom.id (H (i + k))

section Transfer

variable {G : Type*} [AddCommGroup G]
  {k m : ℕ} {π H : ℕ → Type*} [∀ i, AddCommGroup (π i)] [∀ d, AddCommGroup (H d)]
  {γ : ∀ i, π i →+ H (i + k)} {γInv : ∀ i, H (i + k) →+ π i}
  {ι : G →+ H (m + k)} {ρ : H (m + k) →+ G}

/-- Left cancellation $\gamma_i^{-1}(\gamma_i(x)) = x$ for `IsLoopShiftIso`. -/
lemma IsLoopShiftIso.left_inv (hA : IsLoopShiftIso k γ γInv) (i : ℕ) (x : π i) :
    γInv i (γ i x) = x :=
  DFunLike.congr_fun (hA i).1 x

/-- Right cancellation $\gamma_i(\gamma_i^{-1}(y)) = y$ for `IsLoopShiftIso`. -/
lemma IsLoopShiftIso.right_inv (hA : IsLoopShiftIso k γ γInv) (i : ℕ) (y : H (i + k)) :
    γ i (γInv i y) = y :=
  DFunLike.congr_fun (hA i).2 y

/-- Degree-$i$ additive group isomorphism $\pi_i \simeq H_{i+k}$ induced by `IsLoopShiftIso`. -/
@[expose]
def IsLoopShiftIso.addEquiv (hA : IsLoopShiftIso k γ γInv) (i : ℕ) : π i ≃+ H (i + k) where
  toFun := γ i
  invFun := γInv i
  left_inv := hA.left_inv i
  right_inv := hA.right_inv i
  map_add' := (γ i).map_add

/-- Forward application of `IsLoopShiftIso.addEquiv` evaluates $\gamma_i$. -/
@[simp, grind =]
lemma IsLoopShiftIso.addEquiv_apply (hA : IsLoopShiftIso k γ γInv) (i : ℕ) (x : π i) :
    hA.addEquiv i x = γ i x :=
  rfl

/-- Inverse application of `IsLoopShiftIso.addEquiv` evaluates $\gamma_i^{-1}$. -/
@[simp, grind =]
lemma IsLoopShiftIso.addEquiv_symm_apply (hA : IsLoopShiftIso k γ γInv) (i : ℕ) (y : H (i + k)) :
    (hA.addEquiv i).symm y = γInv i y :=
  rfl

/-- The forward graded homomorphism family $\gamma$ of `IsLoopShiftIso` satisfies
`IsGradedBijective` into `iterLoopShift k H`. -/
theorem IsLoopShiftIso.isGradedBijective (hA : IsLoopShiftIso k γ γInv) :
    IsGradedBijective (πY := iterLoopShift k H) γ :=
  fun i ↦ (hA.addEquiv i).bijective

/-- The inverse graded homomorphism family $\gamma^{-1}$ of `IsLoopShiftIso` satisfies
`IsGradedBijective` from `iterLoopShift k H` to $\pi$. -/
theorem IsLoopShiftIso.isGradedBijective_inv (hA : IsLoopShiftIso k γ γInv) :
    IsGradedBijective (πX := iterLoopShift k H) (πY := π) γInv :=
  fun i ↦ (hA.addEquiv i).symm.bijective

/-- Transfer of graded Eilenberg–Mac Lane structures along `IsLoopShiftIso`: if $(\gamma,
\gamma^{-1})$ is a $k$-shifted graded additive isomorphism between $\pi$ and $H$, and
$(H, \iota, \rho)$ is a graded $K(G, m + k)$ family, then $(\pi, \gamma_m^{-1} \circ \iota,
\rho \circ \gamma_m)$ is a graded $K(G, m)$ family. -/
theorem IsLoopShiftIso.isEilenbergMacLaneGraded_of_target
    (hA : IsLoopShiftIso k γ γInv)
    (hEM : IsEilenbergMacLaneGraded G (m + k) H ι ρ) :
    IsEilenbergMacLaneGraded G m π ((γInv m).comp ι) (ρ.comp (γ m)) := by
  have hEM' := hEM.iterLoopShift.ofGradedBijective hA.isGradedBijective_inv
  have heq : (hA.isGradedBijective_inv.addEquiv m).symm.toAddMonoidHom = γ m := by
    ext x
    exact (hA.isGradedBijective_inv.addEquiv m).symm_apply_eq.mpr (hA.left_inv m x).symm
  rwa [heq] at hEM'

/-- Under `IsLoopShiftIso` of shift $k$ and `IsEilenbergMacLaneGraded` for $(G, m + k)$ on $H$,
the induced degree-$m$ homomorphisms $(\rho \circ \gamma_m,\, \gamma_m^{-1} \circ \iota)$ satisfy
`IsRepresentableCohomology` between $\pi_m$ and $G$. -/
theorem IsLoopShiftIso.isRepresentableCohomology
    (hA : IsLoopShiftIso k γ γInv)
    (hEM : IsEilenbergMacLaneGraded G (m + k) H ι ρ) :
    IsRepresentableCohomology (ρ.comp (γ m)) ((γInv m).comp ι) :=
  (hA.isEilenbergMacLaneGraded_of_target hEM).isRepresentableCohomology

/-- Precomposing the degree-$m$ shifted representability pair with an additive equivalence
$w : \mathrm{Ho}_X \simeq \pi_m$ transfers `IsRepresentableCohomology` to $\mathrm{Ho}_X$ via
`IsRepresentableCohomology.precompAddEquiv`. -/
theorem IsLoopShiftIso.isRepresentableCohomology_of_addEquiv
    {HoX : Type*} [AddZeroClass HoX]
    (hA : IsLoopShiftIso k γ γInv)
    (hEM : IsEilenbergMacLaneGraded G (m + k) H ι ρ) (w : HoX ≃+ π m) :
    IsRepresentableCohomology ((ρ.comp (γ m)).comp w.toAddMonoidHom)
      (w.symm.toAddMonoidHom.comp ((γInv m).comp ι)) :=
  (hA.isRepresentableCohomology hEM).precompAddEquiv w

/-- Categorical Brown representability synthesis: when $(\gamma, \gamma^{-1})$ satisfies
`IsLoopShiftIso` of shift $k$ and $(H, \iota, \rho)$ is a graded Eilenberg–Mac Lane $K(G, m + k)$
group family, the pulled-back class $\rho \circ \gamma_m : \pi_m \to G$ is a universal cohomology
class on `gradedAddCommGrpObj` of $\pi$ for `gradedUCCohomologyFunctor` at $(G, m)$. -/
theorem IsLoopShiftIso.isUniversalCohomologyClass
    (hA : IsLoopShiftIso k γ γInv)
    (hEM : IsEilenbergMacLaneGraded G (m + k) H ι ρ) :
    IsUniversalCohomologyClass (gradedUCCohomologyFunctor G m)
      (gradedAddCommGrpObj π) (ρ.comp (γ m)) :=
  (hA.isEilenbergMacLaneGraded_of_target hEM).isUniversalCohomologyClass

end Transfer

end LoopShiftTransfers

section KunnethSlant

variable {R M N N₂ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid N₂] [Module R N₂]

/-- Given a commutative semiring $R$, $R$-modules $M$ and $N$, and an $R$-linear functional
$\varphi : M \to_R R$, the left tensor contraction (algebraic Künneth slant evaluation) is the
canonical $R$-linear map $M \otimes_R N \to_R N$ sending each pure tensor $m \otimes_R n$ to
$\varphi(m) \cdot n$, defined as the composite of $\varphi \otimes_R \mathrm{id}_N$
(`TensorProduct.map`) with the left scalar unitor $R \otimes_R N \simeq_R N$
(`TensorProduct.lid`). -/
@[expose]
def kunnethSlant (φ : M →ₗ[R] R) : TensorProduct R M N →ₗ[R] N :=
  (TensorProduct.lid R N).toLinearMap.comp (TensorProduct.map φ LinearMap.id)

/-- Evaluation of `kunnethSlant` on a pure tensor $m \otimes_R n$. -/
@[simp, grind =]
lemma kunnethSlant_tmul (φ : M →ₗ[R] R) (m : M) (n : N) :
    kunnethSlant φ (m ⊗ₜ[R] n) = φ m • n :=
  rfl

variable (R M N) in
/-- Bundled $R$-linear homomorphism sending each $R$-linear functional $\varphi : M \to_R R$ to its
left tensor contraction `kunnethSlant` on $M \otimes_R N \to_R N$. -/
@[expose]
def kunnethSlantLinear : (M →ₗ[R] R) →ₗ[R] (TensorProduct R M N →ₗ[R] N) where
  toFun := kunnethSlant
  map_add' φ ψ := TensorProduct.ext' fun m n ↦ by
    simp only [kunnethSlant_tmul, LinearMap.add_apply, add_smul]
  map_smul' r φ := TensorProduct.ext' fun m n ↦ by
    simp only [kunnethSlant_tmul, LinearMap.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]

/-- Application of `kunnethSlantLinear` returns `kunnethSlant`. -/
@[simp, grind =]
lemma kunnethSlantLinear_apply (φ : M →ₗ[R] R) :
    kunnethSlantLinear R M N φ = kunnethSlant φ :=
  rfl

/-- Uniqueness of `kunnethSlant`: any $R$-linear homomorphism $f : M \otimes_R N \to_R N$ sending
every pure tensor $m \otimes_R n$ to $\varphi(m) \cdot n$ equals `kunnethSlant` along $\varphi$. -/
theorem eq_kunnethSlant_of_tmul_eq {φ : M →ₗ[R] R} {f : TensorProduct R M N →ₗ[R] N}
    (hf : ∀ (m : M) (n : N), f (m ⊗ₜ[R] n) = φ m • n) :
    f = kunnethSlant φ :=
  TensorProduct.ext' fun m n ↦ (hf m n).trans (kunnethSlant_tmul φ m n).symm

/-- Universal pure-tensor characterization of `kunnethSlant`: an $R$-linear homomorphism
$f : M \otimes_R N \to_R N$ equals `kunnethSlant` along $\varphi$ if and only if
$f(m \otimes_R n) = \varphi(m) \cdot n$ for all $m \in M$ and $n \in N$. -/
theorem eq_kunnethSlant_iff (φ : M →ₗ[R] R) (f : TensorProduct R M N →ₗ[R] N) :
    f = kunnethSlant φ ↔ ∀ (m : M) (n : N), f (m ⊗ₜ[R] n) = φ m • n :=
  ⟨fun h m n ↦ h ▸ kunnethSlant_tmul φ m n, eq_kunnethSlant_of_tmul_eq⟩

/-- Universal pure-tensor characterization of `kunnethSlantLinear`: an $R$-linear homomorphism
$F : \mathrm{Hom}_R(M, R) \to_R \mathrm{Hom}_R(M \otimes_R N, N)$ equals `kunnethSlantLinear` if
and only if $F(\varphi)(m \otimes_R n) = \varphi(m) \cdot n$ for all
$\varphi \in \mathrm{Hom}_R(M, R)$, $m \in M$, and $n \in N$. -/
theorem eq_kunnethSlantLinear_iff (F : (M →ₗ[R] R) →ₗ[R] (TensorProduct R M N →ₗ[R] N)) :
    F = kunnethSlantLinear R M N ↔
      ∀ (φ : M →ₗ[R] R) (m : M) (n : N), F φ (m ⊗ₜ[R] n) = φ m • n :=
  ⟨fun h φ m n ↦ by rw [h, kunnethSlantLinear_apply, kunnethSlant_tmul],
    fun h ↦ LinearMap.ext fun φ ↦ eq_kunnethSlant_of_tmul_eq (h φ)⟩

/-- Naturality of `kunnethSlant` in the second tensor factor: for every $R$-linear functional
$\varphi : M \to_R R$ and $R$-linear map $g : N \to_R N_2$, precomposing left tensor contraction
along $\varphi$ with $\mathrm{id}_M \otimes_R g$ equals postcomposing with $g$. -/
theorem kunnethSlant_comp_map_id (φ : M →ₗ[R] R) (g : N →ₗ[R] N₂) :
    (kunnethSlant φ).comp (TensorProduct.map (LinearMap.id : M →ₗ[R] M) g) =
      g.comp (kunnethSlant φ) :=
  TensorProduct.ext' fun m n ↦ by
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, kunnethSlant_tmul,
      map_smul]

/-- Pointwise naturality of `kunnethSlant` in the second tensor factor along
$\mathrm{id}_M \otimes_R g$. -/
theorem kunnethSlant_map_id_apply (φ : M →ₗ[R] R) (g : N →ₗ[R] N₂) (z : TensorProduct R M N) :
    kunnethSlant φ (TensorProduct.map (LinearMap.id : M →ₗ[R] M) g z) =
      g (kunnethSlant φ z) :=
  DFunLike.congr_fun (kunnethSlant_comp_map_id φ g) z

/-- Let $\varphi : M \to_R R$ be an $R$-linear functional, $s$ a finite index set,
$e : \iota \to M$, and $\beta : \iota \to N$. If $\varphi(e_i) = 0$ for every $i \in s$ with
$i \ne d$ for a given $d \in s$, then `kunnethSlant` along $\varphi$ sends
$\sum_{i \in s} e_i \otimes_R \beta_i$ to $\varphi(e_d) \cdot \beta_d$. -/
theorem kunnethSlant_sum_tmul_eq_smul {ι : Type*} {s : Finset ι} {d : ι} (hd : d ∈ s)
    (φ : M →ₗ[R] R) (e : ι → M) (β : ι → N) (hvanish : ∀ i ∈ s, i ≠ d → φ (e i) = 0) :
    kunnethSlant φ (∑ i ∈ s, e i ⊗ₜ[R] β i) = φ (e d) • β d := by
  rw [map_sum, Finset.sum_eq_single d]
  · exact kunnethSlant_tmul φ (e d) (β d)
  · intro i hi hid
    rw [kunnethSlant_tmul, hvanish i hi hid, zero_smul]
  · intro hnot
    exact (hnot hd).elim

/-- Dual Kronecker basis extraction: if $\varphi : M \to_R R$ satisfies $\varphi(e_d) = 1$ for
$d \in s$ and $\varphi(e_i) = 0$ for all $i \in s$ with $i \ne d$, then `kunnethSlant` along
$\varphi$ extracts the single slice $\beta_d$ from the tensor sum
$\sum_{i \in s} e_i \otimes_R \beta_i$. -/
theorem kunnethSlant_sum_tmul_eq_single {ι : Type*} {s : Finset ι} {d : ι} (hd : d ∈ s)
    (φ : M →ₗ[R] R) (e : ι → M) (β : ι → N) (hd_one : φ (e d) = 1)
    (hvanish : ∀ i ∈ s, i ≠ d → φ (e i) = 0) :
    kunnethSlant φ (∑ i ∈ s, e i ⊗ₜ[R] β i) = β d := by
  rw [kunnethSlant_sum_tmul_eq_smul hd φ e β hvanish, hd_one, one_smul]

end KunnethSlant

section NaturalCohomologyOperations

section CategoricalYoneda

universe u₁ u₂ w

variable {C : Type u₁} [Category.{u₂} C] {F : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
  {K : C} {u : F.obj (op K)}

/-- Yoneda evaluation formula for natural cohomology operations: if $u \in F(K)$ is a universal
cohomology class (`IsUniversalCohomologyClass`) for $F : C^{\mathrm{op}} \to \mathsf{Ab}$, then
every natural transformation $\Gamma : F \implies E$ into a contravariant functor
$E : C^{\mathrm{op}} \to \mathsf{Type}$ satisfies
$\Gamma_X(c) = E(\mathrm{classify}_X(c)^{\mathrm{op}})(\Gamma_K(u))$ for every $X \in C$ and
$c \in F(X)$. -/
theorem natTrans_app_eq_of_isUniversalCohomologyClass
    (h : IsUniversalCohomologyClass F K u) {E : Cᵒᵖ ⥤ Type w}
    (Γ : F ⋙ forget AddCommGrpCat ⟶ E) (X : C) (c : F.obj (op X)) :
    Γ.app (op X) c = E.map ((h.equiv X).symm c).op (Γ.app (op K) u) := by
  have hnat := ConcreteCategory.congr_hom (Γ.naturality ((h.equiv X).symm c).op) u
  change Γ.app (op X) (F.map ((h.equiv X).symm c).op u) =
    E.map ((h.equiv X).symm c).op (Γ.app (op K) u) at hnat
  conv_lhs => rw [← h.pullback_equiv_symm X c]
  exact hnat

/-- Yoneda uniqueness for natural cohomology operations: given a universal cohomology class
$u \in F(K)$ for $F : C^{\mathrm{op}} \to \mathsf{Ab}$, two natural transformations
$\Gamma_1, \Gamma_2 : F \implies E$ coincide if and only if they agree on $u \in F(K)$. -/
theorem natTrans_ext_of_isUniversalCohomologyClass
    (h : IsUniversalCohomologyClass F K u) {E : Cᵒᵖ ⥤ Type w}
    {Γ₁ Γ₂ : F ⋙ forget AddCommGrpCat ⟶ E}
    (hUniv : Γ₁.app (op K) u = Γ₂.app (op K) u) :
    Γ₁ = Γ₂ := by
  ext X c
  change Γ₁.app (op X.unop) c = Γ₂.app (op X.unop) c
  rw [natTrans_app_eq_of_isUniversalCohomologyClass h Γ₁ X.unop c,
    natTrans_app_eq_of_isUniversalCohomologyClass h Γ₂ X.unop c, hUniv]

/-- Canonical natural cohomology operation induced by a target class $w \in E(K)$ from a
universal cohomology class $u \in F(K)$ (`IsUniversalCohomologyClass`), sending $c \in F(X)$ to
$E(\mathrm{classify}_X(c)^{\mathrm{op}})(w)$. -/
@[expose]
noncomputable def universalExternalOperation
    (h : IsUniversalCohomologyClass F K u) (E : Cᵒᵖ ⥤ Type w) (w : E.obj (op K)) :
    F ⋙ forget AddCommGrpCat ⟶ E where
  app X := TypeCat.ofHom fun c ↦ E.map ((h.equiv X.unop).symm c).op w
  naturality {X Y} f := by
    ext c
    have hcomp : f.unop ≫ (h.equiv X.unop).symm c =
        (h.equiv Y.unop).symm (F.map f c) := by
      simpa only [Quiver.Hom.op_unop] using h.comp_equiv_symm f.unop c
    change E.map ((h.equiv Y.unop).symm (F.map f c)).op w =
      E.map f (E.map ((h.equiv X.unop).symm c).op w)
    rw [← hcomp]
    simp only [op_comp, Functor.map_comp, types_comp_apply, Quiver.Hom.op_unop]

/-- Pointwise evaluation of `universalExternalOperation` at $X \in C$ and $c \in F(X)$. -/
@[grind =]
lemma universalExternalOperation_app
    (h : IsUniversalCohomologyClass F K u) (E : Cᵒᵖ ⥤ Type w) (w : E.obj (op K))
    (X : C) (c : F.obj (op X)) :
    (universalExternalOperation h E w).app (op X) c =
      E.map ((h.equiv X).symm c).op w :=
  rfl

/-- Evaluating `universalExternalOperation` on the universal class $u \in F(K)$ recovers $w$. -/
@[grind =]
theorem universalExternalOperation_app_self
    (h : IsUniversalCohomologyClass F K u) (E : Cᵒᵖ ⥤ Type w) (w : E.obj (op K)) :
    (universalExternalOperation h E w).app (op K) u = w := by
  rw [universalExternalOperation_app, h.equiv_symm_self, op_id, E.map_id, types_id_apply]

/-- Every natural transformation $\Gamma : F \implies E$ equals `universalExternalOperation`
evaluated at $\Gamma_K(u)$. -/
theorem universalExternalOperation_eq_self
    (h : IsUniversalCohomologyClass F K u) {E : Cᵒᵖ ⥤ Type w}
    (Γ : F ⋙ forget AddCommGrpCat ⟶ E) :
    universalExternalOperation h E (Γ.app (op K) u) = Γ :=
  natTrans_ext_of_isUniversalCohomologyClass h (universalExternalOperation_app_self h E _)

/-- Brown–Yoneda classification bijection between natural transformations
`F ⋙ forget AddCommGrpCat ⟶ E` and elements of $E(K)$ via evaluation at a universal cohomology
class $u \in F(K)$. -/
@[expose]
noncomputable def natTransEquivOfIsUniversalCohomologyClass
    (h : IsUniversalCohomologyClass F K u) (E : Cᵒᵖ ⥤ Type w) :
    (F ⋙ forget AddCommGrpCat ⟶ E) ≃ E.obj (op K) where
  toFun Γ := Γ.app (op K) u
  invFun w := universalExternalOperation h E w
  left_inv Γ := universalExternalOperation_eq_self h Γ
  right_inv w := universalExternalOperation_app_self h E w

end CategoricalYoneda

section FunctorialKunnethSlicing

universe u₁ u₂ v w

variable {C : Type u₁} [Category.{u₂} C]

/-- Given an $R$-module $M$ and a contravariant $R$-module-valued functor
$N : C^{\mathrm{op}} \to \mathsf{Mod}_R$, `tensorLeftFunctor R M N` sends $X$ to $M \otimes_R N(X)$
and $f : X^{\mathrm{op}} \to Y^{\mathrm{op}}$ to $\mathrm{id}_M \otimes_R N(f)$. -/
@[expose]
def tensorLeftFunctor (R : Type v) [CommRing R] (M : Type w) [AddCommGroup M] [Module R M]
    (N : Cᵒᵖ ⥤ ModuleCat.{w} R) : Cᵒᵖ ⥤ ModuleCat.{w} R where
  obj X := ModuleCat.of R (TensorProduct R M (N.obj X))
  map f := ModuleCat.ofHom (TensorProduct.map (LinearMap.id : M →ₗ[R] M) (N.map f).hom)
  map_id X := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m n
    rw [N.map_id]
    simp only [ModuleCat.hom_id, ModuleCat.hom_ofHom, LinearMap.id_coe,
      TensorProduct.map_tmul, id_eq]
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m n
    simp only [Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]

/-- Functorial Künneth slant natural transformation `tensorLeftFunctor R M N ⟶ N` induced by an
$R$-linear functional $\varphi : M \to_R R$, having component `kunnethSlant φ` at every object. -/
@[expose]
def kunnethSlantNatTrans {R : Type v} [CommRing R] {M : Type w} [AddCommGroup M] [Module R M]
    (N : Cᵒᵖ ⥤ ModuleCat.{w} R) (φ : M →ₗ[R] R) :
    tensorLeftFunctor R M N ⟶ N where
  app X := ModuleCat.ofHom (kunnethSlant φ)
  naturality {X Y} f := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m n
    change kunnethSlant φ
        (TensorProduct.map (LinearMap.id : M →ₗ[R] M) (N.map f).hom (m ⊗ₜ[R] n)) =
      (N.map f).hom (kunnethSlant φ (m ⊗ₜ[R] n))
    exact kunnethSlant_map_id_apply φ (N.map f).hom (m ⊗ₜ[R] n)

/-- Evaluating `kunnethSlantNatTrans` at an object $X$ gives `kunnethSlant φ`. -/
@[simp, grind =]
lemma kunnethSlantNatTrans_app {R : Type v} [CommRing R] {M : Type w} [AddCommGroup M] [Module R M]
    (N : Cᵒᵖ ⥤ ModuleCat.{w} R) (φ : M →ₗ[R] R) (X : Cᵒᵖ) (z : TensorProduct R M (N.obj X)) :
    ((kunnethSlantNatTrans N φ).app X).hom z = kunnethSlant φ z :=
  rfl

/-- Künneth slant slicing of natural cohomology operations: given a universal cohomology class
$u \in F(K)$, a natural transformation $\Gamma : F \implies M \otimes_R N(-)$, and an $R$-linear
functional $\varphi : M \to_R R$, the sliced operation
$\Gamma \gg (\mathrm{kunnethSlant}(\varphi))$ is uniquely determined by
$\mathrm{kunnethSlant}(\varphi)(\Gamma_K(u))$. -/
theorem natTrans_kunnethSlice_eq
    {R : Type v} [CommRing R]
    {F : Cᵒᵖ ⥤ AddCommGrpCat.{w}} {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u)
    {M : Type w} [AddCommGroup M] [Module R M]
    {N : Cᵒᵖ ⥤ ModuleCat.{w} R} (φ : M →ₗ[R] R)
    (Γ : F ⋙ forget AddCommGrpCat ⟶ tensorLeftFunctor R M N ⋙ forget (ModuleCat.{w} R))
    (X : C) (c : F.obj (op X)) :
    ((Γ ≫ Functor.whiskerRight (kunnethSlantNatTrans N φ) (forget (ModuleCat.{w} R))).app (op X))
      c = N.map ((h.equiv X).symm c).op (kunnethSlant φ (Γ.app (op K) u)) :=
  natTrans_app_eq_of_isUniversalCohomologyClass h
    (Γ ≫ Functor.whiskerRight (kunnethSlantNatTrans N φ) (forget (ModuleCat.{w} R))) X c

end FunctorialKunnethSlicing

section AdditivePullbackUniqueness

/-- Uniqueness of pullback-commuting operations from a right inverse: if $\Gamma_{X,1},
\Gamma_{X,2} : H_X \to H_{\mathrm{equiv},X}$ both satisfy $\Gamma_{X,i}(\mathrm{pullback}_X(f,
u)) = \mathrm{pullback}_{\mathrm{equiv}}(f, \Gamma_{\mathrm{univ},i}(u))$ for all $f, u$,
$\mathrm{classify} : H_X \to \mathrm{Ho}_X$ is a right inverse to $f \mapsto
\mathrm{pullback}_X(f, \iota_n)$, and $\Gamma_{\mathrm{univ},1}(\iota_n) =
\Gamma_{\mathrm{univ},2}(\iota_n)$, then $\Gamma_{X,1} = \Gamma_{X,2}$. -/
theorem eq_of_rightInverse_pullback {HoX HUniv HEquivUniv HX HEquivX : Type*}
    {pullbackX : HoX → HUniv → HX} {pullbackEquiv : HoX → HEquivUniv → HEquivX}
    {ΓUniv₁ ΓUniv₂ : HUniv → HEquivUniv} {ΓX₁ ΓX₂ : HX → HEquivX}
    (h₁ : ∀ (f : HoX) (u : HUniv), ΓX₁ (pullbackX f u) = pullbackEquiv f (ΓUniv₁ u))
    (h₂ : ∀ (f : HoX) (u : HUniv), ΓX₂ (pullbackX f u) = pullbackEquiv f (ΓUniv₂ u))
    (ιₙ : HUniv) (classify : HX → HoX)
    (hRight : Function.RightInverse classify (fun f ↦ pullbackX f ιₙ))
    (hUniv : ΓUniv₁ ιₙ = ΓUniv₂ ιₙ) :
    ΓX₁ = ΓX₂ := by
  funext α
  have hα : pullbackX (classify α) ιₙ = α := hRight α
  calc
    ΓX₁ α = ΓX₁ (pullbackX (classify α) ιₙ) := by rw [hα]
    _ = pullbackEquiv (classify α) (ΓUniv₁ ιₙ) := h₁ (classify α) ιₙ
    _ = pullbackEquiv (classify α) (ΓUniv₂ ιₙ) := by rw [hUniv]
    _ = ΓX₂ (pullbackX (classify α) ιₙ) := (h₂ (classify α) ιₙ).symm
    _ = ΓX₂ α := by rw [hα]

/-- Additive Brown representability uniqueness of pullback-commuting operations: if
$(\mathrm{ev}, \mathrm{classify})$ satisfies `IsRepresentableCohomology` with
$\mathrm{ev}(f) = \mathrm{pullback}_X(f, \iota_n)$, then any two operations satisfying pullback
commutation with the same value on $\iota_n$ coincide. -/
theorem eq_of_isRepresentableCohomology_pullback
    {HoX HUniv HEquivUniv HX HEquivX : Type*} [AddZeroClass HoX] [AddZeroClass HX]
    {pullbackX : HoX → HUniv → HX} {pullbackEquiv : HoX → HEquivUniv → HEquivX}
    {ΓUniv₁ ΓUniv₂ : HUniv → HEquivUniv} {ΓX₁ ΓX₂ : HX → HEquivX}
    (h₁ : ∀ (f : HoX) (u : HUniv), ΓX₁ (pullbackX f u) = pullbackEquiv f (ΓUniv₁ u))
    (h₂ : ∀ (f : HoX) (u : HUniv), ΓX₂ (pullbackX f u) = pullbackEquiv f (ΓUniv₂ u))
    (ιₙ : HUniv) (ev : HoX →+ HX) (classify : HX →+ HoX)
    (hev : ∀ f : HoX, ev f = pullbackX f ιₙ)
    (hRep : IsRepresentableCohomology ev classify)
    (hUniv : ΓUniv₁ ιₙ = ΓUniv₂ ιₙ) :
    ΓX₁ = ΓX₂ :=
  eq_of_rightInverse_pullback h₁ h₂ ιₙ classify
    (fun c ↦ (hev (classify c)).symm.trans (hRep.ev_classify c)) hUniv

end AdditivePullbackUniqueness

end NaturalCohomologyOperations

end PaperLib.AlgebraicTopology
