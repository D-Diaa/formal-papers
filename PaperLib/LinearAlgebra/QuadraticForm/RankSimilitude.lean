module

public import PaperLib.LinearAlgebra.QuadraticForm.Similitude
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Rank Similitudes, Connected General Orthogonal Subgroups, and Free Actions on Linear Maps

For a finite-rank free quadratic space $(S, Q_S)$ of even rank $2k$ over a commutative ring $R$
whose polar Gram determinant is a non-zero-divisor, the determinant scaling identity
$\det(e)^2 = \mu(g)^{2k}$ gives a canonical quadratic sign character
$\sigma : \mathrm{GO}(Q_S) \to R^\times$, $g = (e, u) \mapsto \det(e) u^{-k}$, valued in
$\mu_2(R) = \{r \in R^\times \mid r^2 = 1\}$. Its kernel
`QuadraticMap.specialGeneralOrthogonalGroup` ($\mathrm{GO}(Q_S)^\circ$) fits into the short exact
sequence $1 \to \mathrm{SO}(Q_S) \to \mathrm{GO}(Q_S)^\circ \xrightarrow{\mu} R^\times$.

On $\mathrm{Hom}_K(V, S)$, postcomposition $(g, f) \mapsto g \circ f$ interacts with the quadratic
pullback $\tau(f) := Q_S \circ f$ via $\tau(g \circ f) = \mu(g) \bullet \tau(f)$. Over any
field $K$ with $\mathrm{char}(K) \ne 2$, we prove that $\mathrm{GO}(Q_S)$ acts freely on maps
whose pullback has full rank $r = \dim S$, and that $\mathrm{GO}(Q_S)^\circ$ acts freely on all maps
whose pullback has rank $\ge r - 1$. We also record the rank-stratum dimension formula
$\dim Z_{r,n} = rn - \frac{1}{2}r(r-1) - 1$ and the codimension $n - r + 2$ of
$\tau^{-1}(CZ_{r-2, n})$, together with explicit rank-$4$ examples over $\mathbb{Q}$.

## Main declarations

- `QuadraticMap.similitudeSignChar`, `QuadraticMap.similitudeSignChar_sq`,
  `QuadraticMap.specialGeneralOrthogonalGroup`: the even-rank sign character on $\mathrm{GO}(Q)$
  and the connected/special general orthogonal subgroup $\mathrm{GO}(Q)^\circ$.
- `QuadraticMap.specialSimilitudeMultiplier`,
  `QuadraticMap.kerSpecialSimilitudeMultiplierEquivSO`,
  `QuadraticMap.similitudeSignChar_eq_one_or_neg_one`: the multiplier homomorphism on
  $\mathrm{GO}(Q)^\circ$, its kernel identification with $\mathrm{SO}(Q)$, and the $\{\pm 1\}$
  image bound over integral domains.
- `QuadraticMap.quadPullback`, `QuadraticMap.quadPullback_comp_generalOrthogonal`,
  `QuadraticMap.polarBilinRank`, `QuadraticMap.symRankLocusDim`,
  `QuadraticMap.quadPullbackPreimageCodim`: quadratic pullback $\tau$, polar rank, symmetric rank
  locus dimensions, and preimage codimensions.
- `QuadraticMap.eq_one_of_comp_eq_of_surjective`,
  `QuadraticMap.eq_one_of_comp_eq_of_polarBilinRank_eq`,
  `QuadraticMap.eq_one_of_mem_specialGO_of_comp_eq_of_nondegenerate_restrict`,
  `QuadraticMap.eq_one_of_mem_specialGO_of_comp_eq_of_polarBilinRank`: freeness of
  $\mathrm{GO}(Q_S)$ on rank-$r$ maps and of $\mathrm{GO}(Q_S)^\circ$ on rank $\ge r - 1$ maps.
- `QuadraticMap.splitRankFourQ`, `QuadraticMap.splitRankFourProperSimilitude`,
  `QuadraticMap.splitRankFourImproperRefl`: explicit rank-$4$ examples over $\mathbb{Q}$.
-/

public section

namespace QuadraticMap

open LinearMap (BilinForm)

/-! ### 1. Even-rank sign character and connected general orthogonal subgroup `GO(Q)°` -/

section EvenRankSignChar

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

/-- The connected / orientation-preserving subgroup `GO(Q)° ≤ GO(Q)` in even rank `2 * k`,
defined by `det(e) = u ^ k`. -/
@[expose] def specialGeneralOrthogonalGroup (Q : QuadraticForm R M) (k : ℕ) :
    Subgroup (generalOrthogonalGroup Q) where
  carrier := {g | LinearEquiv.det (generalOrthogonalAutHom Q g) = similitudeMultiplier Q g ^ k}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change LinearEquiv.det (generalOrthogonalAutHom Q (a * b)) =
      similitudeMultiplier Q (a * b) ^ k
    rw [map_mul, map_mul, map_mul, ha, hb, mul_pow]
  inv_mem' := by
    intro a ha
    change LinearEquiv.det (generalOrthogonalAutHom Q a⁻¹) = similitudeMultiplier Q a⁻¹ ^ k
    rw [map_inv, map_inv, map_inv, ha, inv_pow]

/-- Definitional carrier identity for `specialGeneralOrthogonalGroup`. -/
theorem specialGeneralOrthogonalGroup_def (Q : QuadraticForm R M) (k : ℕ) :
    (specialGeneralOrthogonalGroup Q k : Set (generalOrthogonalGroup Q)) =
      {g | LinearEquiv.det (generalOrthogonalAutHom Q g) = similitudeMultiplier Q g ^ k} := rfl

/-- Membership in `specialGeneralOrthogonalGroup Q k` means `det(e) = u ^ k`. -/
@[simp, grind =]
theorem mem_specialGeneralOrthogonalGroup_iff {k : ℕ} {g : generalOrthogonalGroup Q} :
    g ∈ specialGeneralOrthogonalGroup Q k ↔
      LinearEquiv.det (generalOrthogonalAutHom Q g) = similitudeMultiplier Q g ^ k := Iff.rfl

/-- The quadratic sign character `σ : GO(Q) →* Rˣ` in even rank `2 * k`, sending `(e, u)` to
`det(e) * (u ^ k)⁻¹`. -/
@[expose] noncomputable def similitudeSignChar (Q : QuadraticForm R M) (k : ℕ) :
    generalOrthogonalGroup Q →* Rˣ where
  toFun g := LinearEquiv.det (generalOrthogonalAutHom Q g) * (similitudeMultiplier Q g ^ k)⁻¹
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul, mul_pow, mul_inv]
    rw [mul_assoc, mul_left_comm (LinearEquiv.det (generalOrthogonalAutHom Q b)), ← mul_assoc]

/-- Definitional expansion of `similitudeSignChar`. -/
theorem similitudeSignChar_def (Q : QuadraticForm R M) (k : ℕ) :
    similitudeSignChar Q k =
      { toFun := fun g ↦
          LinearEquiv.det (generalOrthogonalAutHom Q g) * (similitudeMultiplier Q g ^ k)⁻¹
        map_one' := by simp
        map_mul' := fun a b ↦ by
          simp only [map_mul, mul_pow, mul_inv]
          rw [mul_assoc, mul_left_comm (LinearEquiv.det (generalOrthogonalAutHom Q b)),
            ← mul_assoc] } := rfl

/-- Evaluation of `similitudeSignChar Q k` on `g`. -/
@[simp, grind =]
theorem similitudeSignChar_apply (Q : QuadraticForm R M) (k : ℕ)
    (g : generalOrthogonalGroup Q) :
    similitudeSignChar Q k g =
      LinearEquiv.det (generalOrthogonalAutHom Q g) * (similitudeMultiplier Q g ^ k)⁻¹ := rfl

/-- The kernel of `similitudeSignChar Q k` is `specialGeneralOrthogonalGroup Q k`. -/
theorem ker_similitudeSignChar (Q : QuadraticForm R M) (k : ℕ) :
    (similitudeSignChar Q k).ker = specialGeneralOrthogonalGroup Q k := by
  ext g
  rw [MonoidHom.mem_ker, similitudeSignChar_apply, mem_specialGeneralOrthogonalGroup_iff,
    mul_inv_eq_one]

/-- When `M` has a finite basis `b` of even cardinality `2 * k` whose polar Gram determinant is a
non-zero-divisor, `(similitudeSignChar Q k g) ^ 2 = 1` for every `g ∈ GO(Q)`. -/
theorem similitudeSignChar_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M)
    (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ∈ nonZeroDivisors R)
    {k : ℕ} (hk : Module.finrank R M = 2 * k) (g : generalOrthogonalGroup Q) :
    similitudeSignChar Q k g ^ 2 = 1 := by
  rw [similitudeSignChar_apply, mul_pow, inv_pow, ← pow_mul, mul_comm k 2, ← hk]
  have hdet := det_sq_eq_similitudeMultiplier_pow_finrank b hG g
  rw [hdet, mul_inv_cancel]

/-- Over an integral domain `R`, under the hypotheses of `similitudeSignChar_sq`, the sign
character takes values in `{1, -1}`. -/
theorem similitudeSignChar_eq_one_or_neg_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [IsDomain R] (b : Module.Basis ι R M)
    (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ≠ 0)
    {k : ℕ} (hk : Module.finrank R M = 2 * k) (g : generalOrthogonalGroup Q) :
    similitudeSignChar Q k g = 1 ∨ similitudeSignChar Q k g = -1 := by
  have hsq : (similitudeSignChar Q k g : R) ^ 2 = 1 := by
    have h := congrArg Units.val (similitudeSignChar_sq b (mem_nonZeroDivisors_of_ne_zero hG) hk g)
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h
  rcases sq_eq_one_iff.mp hsq with hpos | hneg
  · exact Or.inl (Units.ext hpos)
  · exact Or.inr (Units.ext hneg)

/-- Every square-multiplier homothety `r • id` lies in `specialGeneralOrthogonalGroup Q k`
when `M` is free and `Module.finrank R M = 2 * k`. -/
theorem homothetySimilitudeHom_mem_specialGO [Module.Free R M]
    (Q : QuadraticForm R M) {k : ℕ} (hk : Module.finrank R M = 2 * k) (r : Rˣ) :
    homothetySimilitudeHom Q r ∈ specialGeneralOrthogonalGroup Q k := by
  rw [mem_specialGeneralOrthogonalGroup_iff, similitudeMultiplier_homothetySimilitudeHom]
  have hlin : (generalOrthogonalAutHom Q (homothetySimilitudeHom Q r)).toLinearMap =
      (r : R) • LinearMap.id := by
    ext x
    change ((r • x : M)) = (r : R) • x
    rfl
  ext
  rw [LinearEquiv.coe_det, hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, hk,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm 2 k]

/-- The multiplier homomorphism restricted to `specialGeneralOrthogonalGroup Q k`. -/
@[expose] def specialSimilitudeMultiplier (Q : QuadraticForm R M) (k : ℕ) :
    specialGeneralOrthogonalGroup Q k →* Rˣ :=
  (similitudeMultiplier Q).comp (specialGeneralOrthogonalGroup Q k).subtype

/-- Definitional expansion of `specialSimilitudeMultiplier`. -/
theorem specialSimilitudeMultiplier_def (Q : QuadraticForm R M) (k : ℕ) :
    specialSimilitudeMultiplier Q k =
      (similitudeMultiplier Q).comp (specialGeneralOrthogonalGroup Q k).subtype := rfl

/-- Evaluation of `specialSimilitudeMultiplier`. -/
@[simp, grind =]
theorem specialSimilitudeMultiplier_apply (Q : QuadraticForm R M) (k : ℕ)
    (g : specialGeneralOrthogonalGroup Q k) :
    specialSimilitudeMultiplier Q k g = similitudeMultiplier Q g.1 := rfl

/-- The special orthogonal group `SO(Q) ≤ O(Q)`: orthogonal automorphisms with `det(e) = 1`. -/
@[expose] def specialOrthogonalSubgroup (Q : QuadraticForm R M) :
    Subgroup (TauCeti.QuadraticMap.orthogonalGroup Q) where
  carrier := {e | LinearEquiv.det (e : M ≃ₗ[R] M) = 1}
  one_mem' := by simp
  mul_mem' := fun ha hb ↦ by
    change LinearEquiv.det _ = 1
    rw [Submonoid.coe_mul, map_mul, ha, hb, one_mul]
  inv_mem' := fun ha ↦ by
    change LinearEquiv.det _ = 1
    rw [Subgroup.coe_inv, map_inv, ha, inv_one]

/-- Definitional carrier identity for `specialOrthogonalSubgroup`. -/
theorem specialOrthogonalSubgroup_def (Q : QuadraticForm R M) :
    (specialOrthogonalSubgroup Q : Set (TauCeti.QuadraticMap.orthogonalGroup Q)) =
      {e : TauCeti.QuadraticMap.orthogonalGroup Q | LinearEquiv.det (e : M ≃ₗ[R] M) = 1} := rfl

/-- Membership in `specialOrthogonalSubgroup Q` means `det(e) = 1`. -/
@[simp, grind =]
theorem mem_specialOrthogonalSubgroup_iff {e : TauCeti.QuadraticMap.orthogonalGroup Q} :
    e ∈ specialOrthogonalSubgroup Q ↔ LinearEquiv.det (e : M ≃ₗ[R] M) = 1 := Iff.rfl

/-- Canonical group isomorphism between the kernel of `specialSimilitudeMultiplier Q k` and
`specialOrthogonalSubgroup Q` (`1 → SO(Q) → GO(Q)° → Rˣ`). -/
@[expose] def kerSpecialSimilitudeMultiplierEquivSO (Q : QuadraticForm R M) (k : ℕ) :
    (specialSimilitudeMultiplier Q k).ker ≃* specialOrthogonalSubgroup Q where
  toFun g :=
    ⟨kerSimilitudeMultiplierEquivOrthogonalGroup Q ⟨g.1.1, g.2⟩, by
      rw [mem_specialOrthogonalSubgroup_iff, kerSimilitudeMultiplierEquivOrthogonalGroup_apply]
      have hdet := mem_specialGeneralOrthogonalGroup_iff.mp g.1.2
      have hu : similitudeMultiplier Q g.1.1 = 1 := g.2
      rw [hu, one_pow] at hdet
      exact hdet⟩
  invFun e :=
    ⟨⟨(kerSimilitudeMultiplierEquivOrthogonalGroup Q).symm e.1, by
      rw [mem_specialGeneralOrthogonalGroup_iff, generalOrthogonalAutHom_apply,
        similitudeMultiplier_apply]
      change LinearEquiv.det (e.1 : M ≃ₗ[R] M) = (1 : Rˣ) ^ k
      rw [one_pow]
      exact mem_specialOrthogonalSubgroup_iff.mp e.2⟩, rfl⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (g.2 : similitudeMultiplier Q g.1.1 = 1).symm
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Definitional expansion of `kerSpecialSimilitudeMultiplierEquivSO` on elements. -/
theorem kerSpecialSimilitudeMultiplierEquivSO_def (Q : QuadraticForm R M) (k : ℕ)
    (g : (specialSimilitudeMultiplier Q k).ker) :
    (kerSpecialSimilitudeMultiplierEquivSO Q k g : TauCeti.QuadraticMap.orthogonalGroup Q) =
      kerSimilitudeMultiplierEquivOrthogonalGroup Q ⟨g.1.1, g.2⟩ := rfl

/-- Evaluation of `kerSpecialSimilitudeMultiplierEquivSO`. -/
@[simp, grind =]
theorem kerSpecialSimilitudeMultiplierEquivSO_apply (Q : QuadraticForm R M) (k : ℕ)
    (g : (specialSimilitudeMultiplier Q k).ker) :
    ((kerSpecialSimilitudeMultiplierEquivSO Q k g : TauCeti.QuadraticMap.orthogonalGroup Q) :
      M ≃ₗ[R] M) = generalOrthogonalAutHom Q g.1.1 := rfl

end EvenRankSignChar

/-! ### 2. Quadratic pullback, polar rank, and symmetric determinantal dimensions -/

section PullbackAndDimensions

variable {R V S : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup S] [Module R S]

/-- Pullback of a quadratic form `Q_S : QuadraticForm R S` along a linear map `f : V →ₗ[R] S`,
defined by `τ(f)(v) = Q_S(f(v))`. -/
@[expose] def quadPullback (Q_S : QuadraticForm R S) (f : V →ₗ[R] S) : QuadraticForm R V :=
  Q_S.comp f

/-- Definitional expansion of `quadPullback`. -/
theorem quadPullback_def (Q_S : QuadraticForm R S) (f : V →ₗ[R] S) :
    quadPullback Q_S f = Q_S.comp f := rfl

/-- Pointwise evaluation of `quadPullback Q_S f` at `v`. -/
@[simp, grind =]
theorem quadPullback_apply (Q_S : QuadraticForm R S) (f : V →ₗ[R] S) (v : V) :
    quadPullback Q_S f v = Q_S (f v) := rfl

/-- Polar bilinear form of `quadPullback Q_S f` is `Q_S.polarBilin.compl₁₂ f f`. -/
@[simp]
theorem polarBilin_quadPullback (Q_S : QuadraticForm R S) (f : V →ₗ[R] S) :
    (quadPullback Q_S f).polarBilin = Q_S.polarBilin.compl₁₂ f f := by
  ext u v
  simp only [QuadraticMap.polarBilin_apply_apply, LinearMap.compl₁₂_apply, quadPullback_apply,
    QuadraticMap.polar, ← map_add f]

/-- Postcomposing `f : V →ₗ[R] S` by `g ∈ GO(Q_S)` scales `quadPullback Q_S f` by `μ(g)`. -/
@[grind =]
theorem quadPullback_comp_generalOrthogonal (Q_S : QuadraticForm R S)
    (g : generalOrthogonalGroup Q_S) (f : V →ₗ[R] S) :
    quadPullback Q_S ((generalOrthogonalAutHom Q_S g).toLinearMap ∘ₗ f) =
      (similitudeMultiplier Q_S g : R) • quadPullback Q_S f := by
  ext v
  simp only [quadPullback_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, smul_apply,
    smul_eq_mul]
  exact g.2.apply (f v)

end PullbackAndDimensions

section FieldRankDimensions

/-- Rank of the polar symmetric bilinear form of a quadratic form `Q : QuadraticForm K V` over a
field `K`, defined as `Module.finrank K (LinearMap.range Q.polarBilin)` (which takes the junk value
`0` if the range is infinite-dimensional). -/
@[expose] noncomputable def polarBilinRank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : ℕ :=
  Module.finrank K (LinearMap.range Q.polarBilin)

/-- Definitional expansion of `polarBilinRank`. -/
theorem polarBilinRank_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) :
    polarBilinRank Q = Module.finrank K (LinearMap.range Q.polarBilin) := rfl

/-- Upper bound `polarBilinRank (quadPullback Q_S f) ≤ Module.finrank K (LinearMap.range f)` for
any `f : V →ₗ[K] S` into a finite-dimensional space `S`. -/
theorem polarBilinRank_quadPullback_le_finrank_range {K V S : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    (Q_S : QuadraticForm K S) (f : V →ₗ[K] S) :
    polarBilinRank (quadPullback Q_S f) ≤ Module.finrank K (LinearMap.range f) := by
  rw [polarBilinRank_def]
  have hker_le : LinearMap.ker f ≤ LinearMap.ker (quadPullback Q_S f).polarBilin := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    ext w
    simp only [polarBilin_quadPullback, LinearMap.compl₁₂_apply, LinearMap.zero_apply,
      hv, map_zero]
  let q : (V ⧸ LinearMap.ker f) →ₗ[K] (V ⧸ LinearMap.ker (quadPullback Q_S f).polarBilin) :=
    Submodule.mapQ (LinearMap.ker f) (LinearMap.ker (quadPullback Q_S f).polarBilin)
      LinearMap.id hker_le
  have hq_surj : Function.Surjective q := fun x ↦ by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  have hfin_f : FiniteDimensional K (V ⧸ LinearMap.ker f) :=
    (LinearMap.quotKerEquivRange f).symm.finiteDimensional
  have hle_rank :
      Module.finrank K (V ⧸ LinearMap.ker (quadPullback Q_S f).polarBilin) ≤
        Module.finrank K (V ⧸ LinearMap.ker f) :=
    LinearMap.finrank_le_finrank_of_surjective hq_surj
  rw [(LinearMap.quotKerEquivRange (quadPullback Q_S f).polarBilin).finrank_eq.symm]
  exact hle_rank.trans_eq (LinearMap.quotKerEquivRange f).finrank_eq

/-- Dimension formula `r * n - r * (r - 1) / 2 - 1` for the locus `Z_{r, n} ⊂ ℙ(Sym² V^\vee)`
of rank-`r` quadrics in `n` variables (`1 ≤ r ≤ n`). -/
@[expose] def symRankLocusDim (r n : ℕ) : ℕ :=
  r * n - r * (r - 1) / 2 - 1

/-- Definitional expansion of `symRankLocusDim`. -/
theorem symRankLocusDim_def (r n : ℕ) :
    symRankLocusDim r n = r * n - r * (r - 1) / 2 - 1 := rfl

/-- Codimension formula `n - r + 2` for `τ⁻¹(CZ_{r - 2, n}) ⊂ Hom(V, S)` when `r ≤ n + 2`. -/
@[expose] def quadPullbackPreimageCodim (r n : ℕ) : ℕ :=
  n - r + 2

/-- Definitional expansion of `quadPullbackPreimageCodim`. -/
theorem quadPullbackPreimageCodim_def (r n : ℕ) :
    quadPullbackPreimageCodim r n = n - r + 2 := rfl

/-- Exact dimension formula for `r = 4`: `symRankLocusDim 4 n = 4 * n - 7`. -/
@[simp]
theorem symRankLocusDim_four (n : ℕ) : symRankLocusDim 4 n = 4 * n - 7 := by
  rw [symRankLocusDim_def]
  have h : 4 * (4 - 1) / 2 = 6 := by decide
  rw [h]
  omega

/-- Exact codimension of `τ⁻¹(CZ_{2, n})` in `Hom(V, S)` for `r = 4` (`4 ≤ n`): `n - 2`. -/
theorem quadPullbackPreimageCodim_four {n : ℕ} (hn : 4 ≤ n) :
    quadPullbackPreimageCodim 4 n = n - 2 := by
  rw [quadPullbackPreimageCodim_def]
  omega

/-- Equivariant connectivity cutoff `2 * codim - 1 = 2 * n - 5` for `r = 4` (`4 ≤ n`). -/
theorem connectivityCutoff_four {n : ℕ} (hn : 4 ≤ n) :
    2 * quadPullbackPreimageCodim 4 n - 1 = 2 * n - 5 := by
  rw [quadPullbackPreimageCodim_def]
  omega

end FieldRankDimensions

/-! ### 3. Freeness of similitude actions on linear maps -/

section FreeActions

variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup S] [Module K S]

/-- Surjectivity of `f : V →ₗ[K] S` onto a nonzero quadratic space `(S, Q_S)` implies that only
`1 ∈ GO(Q_S)` fixes `f` under left composition. -/
theorem eq_one_of_comp_eq_of_surjective {Q_S : QuadraticForm K S}
    (hQ : Q_S ≠ 0) {f : V →ₗ[K] S} (hsurj : Function.Surjective f)
    {g : generalOrthogonalGroup Q_S}
    (hfix : (generalOrthogonalAutHom Q_S g).toLinearMap ∘ₗ f = f) : g = 1 := by
  have he_eq : (generalOrthogonalAutHom Q_S g).toLinearMap = LinearMap.id :=
    LinearMap.ext fun y ↦ by
      obtain ⟨v, rfl⟩ := hsurj y
      simpa using LinearMap.congr_fun hfix v
  have he : generalOrthogonalAutHom Q_S g = LinearEquiv.refl K S :=
    LinearEquiv.toLinearMap_injective he_eq
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, Q_S x₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hQ (QuadraticMap.ext hzero)
  have hu_eq : (similitudeMultiplier Q_S g : K) = 1 := by
    have h1 := g.2.apply x₀
    have hgx : (generalOrthogonalAutHom Q_S g) x₀ = x₀ := by
      simpa using LinearEquiv.congr_fun he x₀
    change Q_S ((generalOrthogonalAutHom Q_S g) x₀) =
      (similitudeMultiplier Q_S g : K) • Q_S x₀ at h1
    rw [hgx, smul_eq_mul, mul_comm, eq_comm] at h1
    exact (mul_eq_left₀ hx₀).mp h1
  exact Subtype.ext (Prod.ext he (Units.ext hu_eq))

variable [FiniteDimensional K S]

/-- Triviality of similitude stabilizers on full-rank pullbacks: if
`polarBilinRank (quadPullback Q_S f) = Module.finrank K S` and `Q_S ≠ 0`, then `f` is surjective
and every `g ∈ GO(Q_S)` fixing `f` equals `1`. -/
theorem eq_one_of_comp_eq_of_polarBilinRank_eq {Q_S : QuadraticForm K S}
    (hQ : Q_S ≠ 0) {f : V →ₗ[K] S}
    (hrank : polarBilinRank (quadPullback Q_S f) = Module.finrank K S)
    {g : generalOrthogonalGroup Q_S}
    (hfix : (generalOrthogonalAutHom Q_S g).toLinearMap ∘ₗ f = f) : g = 1 := by
  have hle : Module.finrank K S ≤ Module.finrank K (LinearMap.range f) :=
    hrank ▸ polarBilinRank_quadPullback_le_finrank_range Q_S f
  have htop : LinearMap.range f = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le (LinearMap.range f)) hle)
  exact eq_one_of_comp_eq_of_surjective hQ (LinearMap.range_eq_top.mp htop) hfix

private lemma restrict_polarBilin_nondegenerate_of_finrank_le_polarBilinRank
    {Q_S : QuadraticForm K S} {f : V →ₗ[K] S}
    (hrank : Module.finrank K (LinearMap.range f) ≤ polarBilinRank (quadPullback Q_S f)) :
    LinearMap.BilinForm.Nondegenerate (Q_S.restrict (LinearMap.range f)).polarBilin := by
  let H := LinearMap.range f
  have hker_eq : LinearMap.ker (quadPullback Q_S f).polarBilin =
      (LinearMap.ker (Q_S.restrict H).polarBilin).comap f.rangeRestrict := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.ext_iff,
      polarBilin_quadPullback, LinearMap.compl₁₂_apply, LinearMap.zero_apply,
      QuadraticMap.polarBilin_apply_apply]
    constructor
    · intro hv ⟨y, hy⟩
      obtain ⟨w, rfl⟩ := hy
      exact hv w
    · intro hv w
      exact hv ⟨f w, w, rfl⟩
  have hsurj :
      Function.Surjective
        ((LinearMap.ker (Q_S.restrict H).polarBilin).mkQ.comp f.rangeRestrict) :=
    (Submodule.mkQ_surjective _).comp f.surjective_rangeRestrict
  have hker_dom :
      LinearMap.ker ((LinearMap.ker (Q_S.restrict H).polarBilin).mkQ.comp f.rangeRestrict) =
        LinearMap.ker (quadPullback Q_S f).polarBilin := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, hker_eq]
  have e :
      (V ⧸ LinearMap.ker (quadPullback Q_S f).polarBilin) ≃ₗ[K]
        (H ⧸ LinearMap.ker (Q_S.restrict H).polarBilin) :=
    (Submodule.quotEquivOfEq _ _ hker_dom.symm).trans
      (LinearMap.quotKerEquivOfSurjective _ hsurj)
  have hfin_eq :
      Module.finrank K (H ⧸ LinearMap.ker (Q_S.restrict H).polarBilin) =
        polarBilinRank (quadPullback Q_S f) := by
    rw [← e.finrank_eq, polarBilinRank_def]
    exact (LinearMap.quotKerEquivRange (quadPullback Q_S f).polarBilin).finrank_eq
  have hle_H :
      Module.finrank K H ≤ Module.finrank K (H ⧸ LinearMap.ker (Q_S.restrict H).polarBilin) :=
    hrank.trans_eq hfin_eq.symm
  have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.ker (Q_S.restrict H).polarBilin)
  have hker_fin0 : Module.finrank K (LinearMap.ker (Q_S.restrict H).polarBilin) = 0 := by omega
  have hker_bot : LinearMap.ker (Q_S.restrict H).polarBilin = ⊥ :=
    Submodule.finrank_eq_zero.mp hker_fin0
  have hrefl : LinearMap.IsRefl (Q_S.restrict H).polarBilin :=
    fun x y h ↦ by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
      exact h
  have hnd_lm : LinearMap.Nondegenerate (Q_S.restrict H).polarBilin := by
    rw [LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl]
    intro x hx
    have hxmem : x ∈ LinearMap.ker (Q_S.restrict H).polarBilin :=
      LinearMap.mem_ker.mpr (LinearMap.ext hx)
    rw [hker_bot] at hxmem
    exact hxmem
  exact hnd_lm

/-- Determinant of a linear equivalence fixing a complement `H` pointwise and scaling a
1-dimensional direct summand `L` (`w₀ ∈ L`, `w₀ ≠ 0`) by `c ≠ 0` equals `c`. -/
private lemma det_eq_of_isCompl_fix_scale {H L : Submodule K S}
    (hcompl : IsCompl H L) {w₀ : S} (hw₀ : w₀ ∈ L) (hw₀_ne : w₀ ≠ 0)
    (hL_dim : Module.finrank K L = 1) (e : S ≃ₗ[K] S)
    (hfix : ∀ y ∈ H, e y = y) {c : K} (hc : c ≠ 0) (hscale : e w₀ = c • w₀) :
    (LinearEquiv.det e : K) = c := by
  have hL_span : ∀ z : L, ∃ r : K, (z : S) = r • w₀ := by
    have hw₀L_ne : (⟨w₀, hw₀⟩ : L) ≠ 0 := fun h0 ↦ hw₀_ne (congrArg Subtype.val h0)
    have htop : Submodule.span K {(⟨w₀, hw₀⟩ : L)} = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _)
          (by rw [finrank_span_singleton hw₀L_ne, hL_dim]))
    intro z
    have hz : z ∈ Submodule.span K {(⟨w₀, hw₀⟩ : L)} := by rw [htop]; trivial
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨r, congrArg Subtype.val hr.symm⟩
  let eHL : S ≃ₗ[K] (H × L) := (Submodule.prodEquivOfIsCompl H L hcompl).symm
  let fL : L ≃ₗ[K] L :=
    { toFun := fun z ↦ c • z
      map_add' := fun x y ↦ smul_add c x y
      map_smul' := fun r x ↦ smul_comm c r x
      invFun := fun z ↦ c⁻¹ • z
      left_inv := fun z ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      right_inv := fun z ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc, one_smul] }
  let prodMap : (H × L) ≃ₗ[K] (H × L) := LinearEquiv.prodCongr (LinearEquiv.refl K H) fL
  have hconj :
      eHL.toLinearMap ∘ₗ e.toLinearMap ∘ₗ eHL.symm.toLinearMap = prodMap.toLinearMap := by
    apply LinearMap.ext
    rintro ⟨y, z⟩
    obtain ⟨r, hr⟩ := hL_span z
    have he_yz : e (eHL.symm (y, z)) = (y : S) + c • (z : S) := by
      change e ((y : S) + (z : S)) = (y : S) + c • (z : S)
      rw [map_add, hfix y.1 y.2, hr, map_smul, hscale, smul_comm r c w₀]
    apply eHL.symm.injective
    have lhs_eq :
        eHL.symm ((eHL.toLinearMap ∘ₗ e.toLinearMap ∘ₗ eHL.symm.toLinearMap) (y, z)) =
          e (eHL.symm (y, z)) := eHL.symm_apply_apply _
    have rhs_eq : eHL.symm (prodMap.toLinearMap (y, z)) = (y : S) + c • (z : S) := rfl
    rw [lhs_eq, rhs_eq]
    exact he_yz
  have hdet_conj : (LinearEquiv.det e : K) = LinearMap.det prodMap.toLinearMap := by
    rw [LinearEquiv.coe_det, ← hconj]
    exact (LinearMap.det_conj e.toLinearMap eHL).symm
  rw [hdet_conj]
  have hprod :
      prodMap.toLinearMap = LinearMap.prodMap (LinearMap.id : H →ₗ[K] H) fL.toLinearMap :=
    rfl
  rw [hprod, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  have hfL_map : fL.toLinearMap = c • (LinearMap.id : L →ₗ[K] L) := by
    ext x; rfl
  rw [hfL_map, LinearMap.det_smul, LinearMap.det_id, mul_one, hL_dim, pow_one]

/-- Triviality of special-similitude stabilizers on codimension-at-most-one nondegenerate images:
over any field `K` with `2` invertible, if `(S, Q_S)` is a nondegenerate quadratic space of even
dimension `2 * k` (`k ≥ 1`), `f : V →ₗ[K] S` has `finrank K S - 1 ≤ finrank K (range f)` and
`Q_S|_{range f}` has nondegenerate polar bilinear form, then every `g ∈ GO(Q_S)°` fixing `f`
equals `1`. -/
theorem eq_one_of_mem_specialGO_of_comp_eq_of_nondegenerate_restrict
    [Invertible (2 : K)] {Q_S : QuadraticForm K S} (hQ_nd : Q_S.Nondegenerate)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : Module.finrank K S = 2 * k) {f : V →ₗ[K] S}
    (hdim : Module.finrank K S - 1 ≤ Module.finrank K (LinearMap.range f))
    (hH_nd : LinearMap.BilinForm.Nondegenerate (Q_S.restrict (LinearMap.range f)).polarBilin)
    {g : generalOrthogonalGroup Q_S} (hg : g ∈ specialGeneralOrthogonalGroup Q_S k)
    (hfix : (generalOrthogonalAutHom Q_S g).toLinearMap ∘ₗ f = f) : g = 1 := by
  let H := LinearMap.range f
  by_cases htop : H = ⊤
  · have hS_pos : 0 < Module.finrank K S := by omega
    have : Nontrivial S := Module.nontrivial_of_finrank_pos hS_pos
    have hQ_nz : Q_S ≠ 0 := fun h0 ↦
      LinearMap.BilinForm.not_nondegenerate_zero (R := K) (M := S) (by
        have hpol_nd := QuadraticMap.nondegenerate_polar_iff.mpr hQ_nd
        have hpol0 : Q_S.polarBilin = 0 := by
          ext a b
          simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, h0]
        exact hpol0 ▸ hpol_nd)
    exact eq_one_of_comp_eq_of_surjective hQ_nz (LinearMap.range_eq_top.mp htop) hfix
  · have hH_lt : Module.finrank K H < Module.finrank K S := by
      have hne_top : H < ⊤ := lt_top_iff_ne_top.mpr htop
      simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt hne_top
    have hH_dim : Module.finrank K H = 2 * k - 1 := by
      change Module.finrank K (LinearMap.range f) = 2 * k - 1
      change Module.finrank K (LinearMap.range f) < Module.finrank K S at hH_lt
      omega
    have hfix_H : ∀ y ∈ H, (generalOrthogonalAutHom Q_S g) y = y := by
      rintro y ⟨v, rfl⟩
      exact LinearMap.congr_fun hfix v
    have hH_pos : 0 < Module.finrank K H := by
      change 0 < Module.finrank K (LinearMap.range f)
      omega
    have : Nontrivial H := Module.nontrivial_of_finrank_pos hH_pos
    have hu : (similitudeMultiplier Q_S g : K) = 1 := by
      obtain ⟨y₀, hy₀⟩ : ∃ y₀ : H, Q_S y₀ ≠ 0 := by
        by_contra hzero
        push Not at hzero
        have hq0 : Q_S.restrict H = 0 := QuadraticMap.ext hzero
        have hpol0 : (Q_S.restrict H).polarBilin = 0 := by
          ext a b
          simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hq0]
        exact LinearMap.BilinForm.not_nondegenerate_zero (R := K) (M := H) (hpol0 ▸ hH_nd)
      have h1 := g.2.apply (y₀ : S)
      have hgy := hfix_H y₀.1 y₀.2
      change Q_S ((generalOrthogonalAutHom Q_S g) y₀.1) =
        (similitudeMultiplier Q_S g : K) • Q_S y₀.1 at h1
      rw [hgy, smul_eq_mul, mul_comm, eq_comm] at h1
      exact (mul_eq_left₀ hy₀).mp h1
    have hdet1 : LinearEquiv.det (generalOrthogonalAutHom Q_S g) = 1 := by
      have hdet := mem_specialGeneralOrthogonalGroup_iff.mp hg
      have hu_unit : similitudeMultiplier Q_S g = 1 := Units.ext hu
      rw [hu_unit, one_pow] at hdet
      exact hdet
    have hrefl_S : LinearMap.IsRefl Q_S.polarBilin := fun x y h ↦ by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact h
    have hcompl : IsCompl H (LinearMap.BilinForm.orthogonal Q_S.polarBilin H) :=
      (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hrefl_S).mp hH_nd
    let L := LinearMap.BilinForm.orthogonal Q_S.polarBilin H
    have hL_dim : Module.finrank K L = 1 := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
      change Module.finrank K H + Module.finrank K L = Module.finrank K S at hsum
      omega
    have hL_inv : ∀ w ∈ L, (generalOrthogonalAutHom Q_S g) w ∈ L := by
      intro w hw
      rw [LinearMap.BilinForm.mem_orthogonal_iff] at hw ⊢
      intro y hy
      have hmap : Q_S.polarBilin ((generalOrthogonalAutHom Q_S g) y)
          ((generalOrthogonalAutHom Q_S g) w) = Q_S.polarBilin y w := by
        have hp := g.2.polarBilin y w
        change Q_S.polarBilin ((generalOrthogonalAutHom Q_S g) y)
            ((generalOrthogonalAutHom Q_S g) w) =
          (similitudeMultiplier Q_S g : K) * Q_S.polarBilin y w at hp
        rw [hp, hu, one_mul]
      rw [← hfix_H y hy, hmap]
      exact hw y hy
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ : ∃ w₀ ∈ L, w₀ ≠ 0 := by
      have hL_pos : 0 < Module.finrank K L := by omega
      have : Nontrivial L := Module.nontrivial_of_finrank_pos hL_pos
      obtain ⟨⟨w, hw⟩, hwnz⟩ := exists_ne (0 : L)
      exact ⟨w, hw, fun h0 ↦ hwnz (Subtype.ext h0)⟩
    have h_split : ∀ x : S, ∃ y ∈ H, ∃ z ∈ L, y + z = x := by
      intro x
      have hx : x ∈ H ⊔ L := by rw [hcompl.sup_eq_top]; trivial
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨y, hy, z, hz, rfl⟩
    have hL_span : ∀ z ∈ L, z ∈ Submodule.span K {w₀} := by
      have hw₀L_ne : (⟨w₀, hw₀_mem⟩ : L) ≠ 0 := fun h0 ↦ hw₀_ne (congrArg Subtype.val h0)
      have hspan_top : Submodule.span K {(⟨w₀, hw₀_mem⟩ : L)} = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (le_antisymm (Submodule.finrank_le _)
            (by rw [finrank_span_singleton hw₀L_ne, hL_dim]))
      intro z hz
      have hz' : (⟨z, hz⟩ : L) ∈ Submodule.span K {(⟨w₀, hw₀_mem⟩ : L)} := by
        rw [hspan_top]; trivial
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hz'
      exact Submodule.mem_span_singleton.mpr ⟨r, congrArg Subtype.val hr⟩
    have hgw₀_span : (generalOrthogonalAutHom Q_S g) w₀ ∈ Submodule.span K {w₀} :=
      hL_span _ (hL_inv w₀ hw₀_mem)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hgw₀_span
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hc
      exact hw₀_ne ((generalOrthogonalAutHom Q_S g).injective (hc.symm.trans (map_zero _).symm))
    have hdet_eq_c : (LinearEquiv.det (generalOrthogonalAutHom Q_S g) : K) = c :=
      det_eq_of_isCompl_fix_scale hcompl hw₀_mem hw₀_ne hL_dim
        (generalOrthogonalAutHom Q_S g) hfix_H hc_ne hc.symm
    have hc_eq_one : c = 1 := by
      rw [← hdet_eq_c, hdet1, Units.val_one]
    have hgw₀ : (generalOrthogonalAutHom Q_S g) w₀ = w₀ := by
      rw [← hc, hc_eq_one, one_smul]
    have he_id : generalOrthogonalAutHom Q_S g = LinearEquiv.refl K S := by
      ext x
      obtain ⟨y, hy, z, hz, rfl⟩ := h_split x
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hL_span z hz)
      simp only [LinearEquiv.refl_apply, map_add, map_smul, hfix_H y hy, hgw₀]
    exact Subtype.ext (Prod.ext he_id (Units.ext hu))

/-- Triviality of special-similitude stabilizers on corank-at-most-one pullbacks: over any field
`K` with `2` invertible, if `(S, Q_S)` is a nondegenerate quadratic space of even dimension
`2 * k` (`k ≥ 1`) and `f : V →ₗ[K] S` satisfies
`finrank K S - 1 ≤ polarBilinRank (quadPullback Q_S f)`, then the stabilizer of `f` in
`GO(Q_S)°` is trivial (`g = 1`). -/
theorem eq_one_of_mem_specialGO_of_comp_eq_of_polarBilinRank
    [Invertible (2 : K)] {Q_S : QuadraticForm K S} (hQ_nd : Q_S.Nondegenerate)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : Module.finrank K S = 2 * k) {f : V →ₗ[K] S}
    (hrank : Module.finrank K S - 1 ≤ polarBilinRank (quadPullback Q_S f))
    {g : generalOrthogonalGroup Q_S} (hg : g ∈ specialGeneralOrthogonalGroup Q_S k)
    (hfix : (generalOrthogonalAutHom Q_S g).toLinearMap ∘ₗ f = f) : g = 1 := by
  have hdim_range : Module.finrank K S - 1 ≤ Module.finrank K (LinearMap.range f) :=
    hrank.trans (polarBilinRank_quadPullback_le_finrank_range Q_S f)
  by_cases htop : LinearMap.range f = ⊤
  · have hS_pos : 0 < Module.finrank K S := by omega
    have : Nontrivial S := Module.nontrivial_of_finrank_pos hS_pos
    have hQ_nz : Q_S ≠ 0 := fun h0 ↦
      LinearMap.BilinForm.not_nondegenerate_zero (R := K) (M := S) (by
        have hpol_nd := QuadraticMap.nondegenerate_polar_iff.mpr hQ_nd
        have hpol0 : Q_S.polarBilin = 0 := by
          ext a b
          simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, h0]
        exact hpol0 ▸ hpol_nd)
    exact eq_one_of_comp_eq_of_surjective hQ_nz (LinearMap.range_eq_top.mp htop) hfix
  · have hH_lt : Module.finrank K (LinearMap.range f) < Module.finrank K S := by
      simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)
    have hle_rank : Module.finrank K (LinearMap.range f) ≤ polarBilinRank (quadPullback Q_S f) := by
      omega
    exact eq_one_of_mem_specialGO_of_comp_eq_of_nondegenerate_restrict hQ_nd hk1 hk hdim_range
      (restrict_polarBilin_nondegenerate_of_finrank_le_polarBilinRank hle_rank) hg hfix

end FreeActions

/-! ### 4. Explicit rank-4 examples over `ℚ` -/

section RankFourWitnesses

/-- Split rank-`4` quadratic form `Q(x) = x₀ * x₃ + x₁ * x₂` on `Fin 4 → ℚ`. -/
@[expose] def splitRankFourQ : QuadraticForm ℚ (Fin 4 → ℚ) :=
  LinearMap.BilinMap.toQuadraticMap
    ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 3) +
      (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 2))

/-- Evaluation of `splitRankFourQ`. -/
@[simp, grind =]
theorem splitRankFourQ_apply (x : Fin 4 → ℚ) :
    splitRankFourQ x = x 0 * x 3 + x 1 * x 2 := rfl

/-- Proper rank-`4` similitude `(x₀, x₁, x₂, x₃) ↦ (2x₀, 2x₁, x₂, x₃)` with multiplier `2`
and determinant `4 = 2^2`. -/
@[expose] def splitRankFourProperEquiv : (Fin 4 → ℚ) ≃ₗ[ℚ] (Fin 4 → ℚ) where
  toFun x i := if i = 0 ∨ i = 1 then 2 * x i else x i
  map_add' x y := by
    ext i
    change (if i = 0 ∨ i = 1 then 2 * (x i + y i) else x i + y i) =
      (if i = 0 ∨ i = 1 then 2 * x i else x i) + (if i = 0 ∨ i = 1 then 2 * y i else y i)
    split_ifs <;> ring
  map_smul' r x := by
    ext i
    change (if i = 0 ∨ i = 1 then 2 * (r * x i) else r * x i) =
      r * (if i = 0 ∨ i = 1 then 2 * x i else x i)
    split_ifs <;> ring
  invFun x i := if i = 0 ∨ i = 1 then (2⁻¹ : ℚ) * x i else x i
  left_inv x := by
    ext i
    change (if i = 0 ∨ i = 1 then (2⁻¹ : ℚ) * (if i = 0 ∨ i = 1 then 2 * x i else x i)
      else if i = 0 ∨ i = 1 then 2 * x i else x i) = x i
    fin_cases i <;> norm_num
    · ring
    · ring
  right_inv x := by
    ext i
    change (if i = 0 ∨ i = 1 then 2 * (if i = 0 ∨ i = 1 then (2⁻¹ : ℚ) * x i else x i)
      else if i = 0 ∨ i = 1 then (2⁻¹ : ℚ) * x i else x i) = x i
    fin_cases i <;> norm_num
    · ring
    · ring

/-- Evaluation of `splitRankFourProperEquiv`. -/
@[simp, grind =]
theorem splitRankFourProperEquiv_apply (x : Fin 4 → ℚ) (i : Fin 4) :
    splitRankFourProperEquiv x i = if i = 0 ∨ i = 1 then 2 * x i else x i := rfl

/-- Bundled element of `GO(splitRankFourQ)` with multiplier `2`. -/
def splitRankFourProperSimilitude : generalOrthogonalGroup splitRankFourQ :=
  ⟨(splitRankFourProperEquiv, Units.mk0 2 (by norm_num)), fun x ↦ by
    change splitRankFourQ (splitRankFourProperEquiv x) =
      ((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ) : ℚ) * splitRankFourQ x
    rw [splitRankFourQ_apply, splitRankFourQ_apply, Units.val_mk0]
    have h0 : splitRankFourProperEquiv x 0 = 2 * x 0 := by
      rw [splitRankFourProperEquiv_apply]; simp
    have h1 : splitRankFourProperEquiv x 1 = 2 * x 1 := by
      rw [splitRankFourProperEquiv_apply]; simp
    have h2 : splitRankFourProperEquiv x 2 = x 2 := by
      rw [splitRankFourProperEquiv_apply]; simp
    have h3 : splitRankFourProperEquiv x 3 = x 3 := by
      rw [splitRankFourProperEquiv_apply]; simp
    rw [h0, h1, h2, h3]
    ring⟩

/-- Improper orthogonal reflection `(x₀, x₁, x₂, x₃) ↦ (x₃, x₁, x₂, x₀)` of `splitRankFourQ`
with multiplier `1` and determinant `-1`. -/
@[expose] def splitRankFourImproperEquiv : (Fin 4 → ℚ) ≃ₗ[ℚ] (Fin 4 → ℚ) where
  toFun x := ![x 3, x 1, x 2, x 0]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl
  invFun x := ![x 3, x 1, x 2, x 0]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl

/-- Evaluation of `splitRankFourImproperEquiv`. -/
@[simp, grind =]
theorem splitRankFourImproperEquiv_apply (x : Fin 4 → ℚ) :
    splitRankFourImproperEquiv x = ![x 3, x 1, x 2, x 0] := rfl

/-- Bundled improper element of `GO(splitRankFourQ)` lying outside `GO(splitRankFourQ)°`. -/
def splitRankFourImproperRefl : generalOrthogonalGroup splitRankFourQ :=
  ⟨(splitRankFourImproperEquiv, 1), fun x ↦ by
    change splitRankFourQ (splitRankFourImproperEquiv x) = ((1 : ℚˣ) : ℚ) * splitRankFourQ x
    rw [splitRankFourQ_apply, splitRankFourQ_apply, splitRankFourImproperEquiv_apply,
      Units.val_one, one_mul]
    have h0 : (![x 3, x 1, x 2, x 0] : Fin 4 → ℚ) 0 = x 3 := rfl
    have h1 : (![x 3, x 1, x 2, x 0] : Fin 4 → ℚ) 1 = x 1 := rfl
    have h2 : (![x 3, x 1, x 2, x 0] : Fin 4 → ℚ) 2 = x 2 := rfl
    have h3 : (![x 3, x 1, x 2, x 0] : Fin 4 → ℚ) 3 = x 0 := rfl
    rw [h0, h1, h2, h3]
    ring⟩

/-- `splitRankFourProperSimilitude` has multiplier `2 ≠ 1` and lies in
`specialGeneralOrthogonalGroup splitRankFourQ 2`. -/
theorem splitRankFourProperSimilitude_mem_specialGO :
    Nontrivial (Fin 4 → ℚ) ∧
      similitudeMultiplier splitRankFourQ splitRankFourProperSimilitude ≠ 1 ∧
      splitRankFourProperSimilitude ∈ specialGeneralOrthogonalGroup splitRankFourQ 2 := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro h
    have hval := congrArg (Units.val (α := ℚ)) h
    norm_num [splitRankFourProperSimilitude] at hval
  · rw [mem_specialGeneralOrthogonalGroup_iff]
    ext
    have hmat :
        LinearMap.toMatrix (Pi.basisFun ℚ (Fin 4)) (Pi.basisFun ℚ (Fin 4))
            (generalOrthogonalAutHom splitRankFourQ splitRankFourProperSimilitude).toLinearMap =
          Matrix.diagonal ![2, 2, 1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [splitRankFourProperSimilitude]
    rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix (Pi.basisFun ℚ (Fin 4)), hmat,
      Matrix.det_diagonal]
    norm_num [splitRankFourProperSimilitude, Fin.prod_univ_four]

private lemma splitRankFourImproperRefl_det :
    (LinearEquiv.det (generalOrthogonalAutHom splitRankFourQ splitRankFourImproperRefl) : ℚ) =
      -1 := by
  have hmat :
      LinearMap.toMatrix (Pi.basisFun ℚ (Fin 4)) (Pi.basisFun ℚ (Fin 4))
          (generalOrthogonalAutHom splitRankFourQ splitRankFourImproperRefl).toLinearMap =
        Matrix.of ![![0, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [splitRankFourImproperRefl]
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix (Pi.basisFun ℚ (Fin 4)), hmat]
  norm_num [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove]

/-- `splitRankFourImproperRefl` lies in `GO(splitRankFourQ)` with `similitudeSignChar = -1 ≠ 1`,
so it lies outside `specialGeneralOrthogonalGroup splitRankFourQ 2`. -/
theorem splitRankFourImproperRefl_notMem_specialGO :
    Nontrivial (Fin 4 → ℚ) ∧
      similitudeSignChar splitRankFourQ 2 splitRankFourImproperRefl = -1 ∧
      splitRankFourImproperRefl ∉ specialGeneralOrthogonalGroup splitRankFourQ 2 := by
  have hsign : similitudeSignChar splitRankFourQ 2 splitRankFourImproperRefl = -1 := by
    ext
    simp only [similitudeSignChar_apply, similitudeMultiplier_apply, splitRankFourImproperRefl,
      one_pow, inv_one, mul_one, Units.val_neg, Units.val_one]
    exact splitRankFourImproperRefl_det
  refine ⟨inferInstance, hsign, ?_⟩
  rw [← ker_similitudeSignChar, MonoidHom.mem_ker, hsign]
  intro h
  have hval := congrArg (Units.val (α := ℚ)) h
  norm_num at hval

end RankFourWitnesses

end QuadraticMap
