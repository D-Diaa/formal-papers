module

public import PaperLib.AlgebraicGeometry.GIT.HilbertMumford
public import PaperLib.AlgebraicGeometry.GIT.ProjectiveSemistable

/-!
# Plücker Weight Pairings, VGIT Wall-Crossing, and Flat-Limit Quadric Nets

This module develops variation of Geometric Invariant Theory (VGIT) for pointed nets of quadrics in
$\mathbb{P}^4$ (marked at `AlgebraicGeometry.mvProjVertexSection` $4$ $R$ $4$), together with the
flat-limit quadric net under the standard $\mathrm{SL}_5$ cocharacter and its centralizer-torus
orbit classification via the $\overline{M}_{0,4}$ cross-ratio on $\mathbb{P}^1$:

1. **Special-linear cocharacters and Plücker weights**: $\Lambda_{\mathrm{SL}_n}$, quadratic
   monomial weights $w_r(i, j) = r_i + r_j$, rank-$m$ dual Plücker weights $W_r(\iota)$, and the
   $\mathcal{O}_X(a, b)$ and $\mathcal{O}_X(3, 2)$ pairings on $\mathbb{P}^4$.
2. **Test-curve pairings, flag-adapted bounds, and VGIT wall-crossing**: $(a, b) \mapsto (8a, b)$
   and its inverse on $\{p \mid 8 \mid p_1\}$; flag-adapted bounds ($\Sigma(\iota) \le 15$), wall
   non-stability at $\mathcal{O}_X(3, 2)$, strict semistability at $\iota_0$, and the sign flip
   $W_\varepsilon(\iota_0) = 3\varepsilon$.
3. **Flat-limit quadric nets on $\mathbb{P}^4_K$ and torus equivariance**: for $c : \mathrm{Fin}\,3
   \to K$, the forms $Q_1(c), Q_2(c), Q_3$, homogeneous polynomials $P_1(c), P_2(c), P_3$, locus
   $V_+(P_1(c), P_2(c), P_3) \subseteq \mathbb{P}^4_K$, centralizer torus in $\mathrm{SL}_5(K)$,
   linear action on $K^3$, and locus equivariance under `AlgebraicGeometry.mvProjDiagMap`.
4. **Torus normalizability and $\overline{M}_{0,4}$ cross-ratio orbits**: $R(c) = (c_2 c_0, c_1)$,
   torus-normalizable triples ($\mathbb{Q}$-witnesses), $\mathrm{cr}(c) = (c_2 c_0) / c_1$, normal
   form $(1, 1, \mathrm{cr}(c))$, $\mathrm{Spec}\,F$-section of `projectiveLine F`, and complete
   $(F^\times \times F^\times)$-orbit equivalences.

## Main declarations

* `IsSLCochar`, `slCocharSubgroup`, `quadricMonomialWeightFor`, `pluckerWeightFor`,
  `oxMonomialWeightFor`, `oxThreeTwoPairing`, `quadricNetTestCurveHom`,
  `recoverFromTestCurvePairing`, `IsAdaptedPluckerIndex`, `pluckerIndexSum`, `standardSL5Weight`,
  `standardSL5Cochar`, `pluckerCoordWeight`, `oxThreeTwoMonomialWeight`,
  `leadingAdaptedPluckerIndex`, `standardSL5RayPairing`, `vgitPerturbedWeight`.
* `flatLimitQ1`, `flatLimitQ2`, `flatLimitQ3`, `flatLimitPolyQ1`, `flatLimitPolyQ2`,
  `flatLimitPolyQ3`, `flatLimitNetIdeal`, `flatLimitZeroLocus`, `centralizerTorusUnits`,
  `centralizerTorusDiag`, `centralizerTorusSL5`, `centralizerTorusEnd`, `centralizerTorusProjMap`,
  `centralizerTorusProjIso`, `centralizerTorusCoeffRep`, `centralizerTorusCoeffMulAction`,
  `preimage_flatLimitZeroLocus`, `markedPointR`, `IsTorusNormalizable`, `m04CrossRatio`,
  `flatLimitNormalForm`, `markedCrossRatioSection`, `exists_torus_eq_iff_m04CrossRatio_eq`,
  `exists_torus_eq_iff_markedCrossRatioSection_eq`, `orbit_eq_orbit_iff_m04CrossRatio_eq`,
  `orbit_eq_orbit_iff_markedCrossRatioSection_eq`.
-/

@[expose] public section

open CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

/-! ### Special-linear cocharacters, quadratic monomial weights, and Plücker weights -/

section SLCocharactersAndPluckerWeights

/-- Predicate $\sum_i r_i = 0$ defining diagonal cocharacters of $\mathrm{SL}_n$. -/
def IsSLCochar {n : ℕ} (r : Fin n → ℤ) : Prop := (∑ i : Fin n, r i) = 0

/-- Definitional equality characterizing `AlgebraicGeometry.IsSLCochar` as $\sum_i r_i = 0$. -/
theorem isSLCochar_def {n : ℕ} (r : Fin n → ℤ) : IsSLCochar r = ((∑ i : Fin n, r i) = 0) := rfl

/-- A weight vector $r : \mathrm{Fin}\,n \to \mathbb{Z}$ lies in $\Lambda_{\mathrm{SL}_n}$ iff
$\sum_i r_i = 0$. -/
@[simp, grind =] theorem isSLCochar_iff {n : ℕ} (r : Fin n → ℤ) :
    IsSLCochar r ↔ (∑ i : Fin n, r i) = 0 := Iff.rfl

/-- Decidability of `AlgebraicGeometry.IsSLCochar`. -/
instance instDecidableIsSLCochar {n : ℕ} (r : Fin n → ℤ) : Decidable (IsSLCochar r) :=
  inferInstanceAs (Decidable ((∑ i : Fin n, r i) = 0))

/-- The zero weight vector defines the trivial diagonal cocharacter of $\mathrm{SL}_n$. -/
theorem isSLCochar_zero (n : ℕ) : IsSLCochar (0 : Fin n → ℤ) := by simp

/-- Pointwise sums of $\mathrm{SL}_n$ cocharacters are $\mathrm{SL}_n$ cocharacters. -/
theorem IsSLCochar.add {n : ℕ} {r₁ r₂ : Fin n → ℤ} (h₁ : IsSLCochar r₁) (h₂ : IsSLCochar r₂) :
    IsSLCochar (r₁ + r₂) := by
  rw [isSLCochar_iff] at h₁ h₂ ⊢; simp [Finset.sum_add_distrib, h₁, h₂]

/-- Negating an $\mathrm{SL}_n$ cocharacter weight yields an $\mathrm{SL}_n$ cocharacter weight. -/
theorem IsSLCochar.neg {n : ℕ} {r : Fin n → ℤ} (h : IsSLCochar r) : IsSLCochar (-r) := by
  rw [isSLCochar_iff] at h ⊢; simp [h]

/-- Negative witness: the constant weight $1$ on `Fin 5` is not in $\Lambda_{\mathrm{SL}_5}$. -/
theorem not_isSLCochar_const_one : ¬ IsSLCochar (fun _ : Fin 5 ↦ (1 : ℤ)) := by
  rw [isSLCochar_iff]; decide

/-- Additive subgroup $\Lambda_{\mathrm{SL}_n} \le \mathbb{Z}^n$ of $\mathrm{SL}_n$ cocharacters. -/
def slCocharSubgroup (n : ℕ) : AddSubgroup (Fin n → ℤ) where
  carrier := {r | IsSLCochar r}
  zero_mem' := isSLCochar_zero n
  add_mem' := IsSLCochar.add
  neg_mem' := IsSLCochar.neg

/-- Underlying carrier set of `AlgebraicGeometry.slCocharSubgroup n`. -/
theorem slCocharSubgroup_def (n : ℕ) :
    (slCocharSubgroup n : Set (Fin n → ℤ)) = {r | IsSLCochar r} := rfl

/-- Membership in `AlgebraicGeometry.slCocharSubgroup n` is equivalent to `IsSLCochar`. -/
@[simp, grind =] theorem mem_slCocharSubgroup_iff {n : ℕ} {r : Fin n → ℤ} :
    r ∈ slCocharSubgroup n ↔ IsSLCochar r := Iff.rfl

/-- Weight $w_r(i, j) = r_i + r_j$ of $r : \mathrm{Fin}\,n \to \mathbb{Z}$ on $X_i X_j$. -/
def quadricMonomialWeightFor {n : ℕ} (r : Fin n → ℤ) (i j : Fin n) : ℤ := r i + r j

/-- Evaluation formula $w_r(i, j) = r_i + r_j$ for `AlgebraicGeometry.quadricMonomialWeightFor`. -/
@[simp, grind =] theorem quadricMonomialWeightFor_apply {n : ℕ} (r : Fin n → ℤ) (i j : Fin n) :
    quadricMonomialWeightFor r i j = r i + r j := rfl

/-- Dual Plücker weight $W_r(\iota) = \sum_\alpha -(r_{i_\alpha} + r_{j_\alpha})$ at $\iota$. -/
def pluckerWeightFor {n m : ℕ} (r : Fin n → ℤ) (idx : Fin m → Fin n × Fin n) : ℤ :=
  ∑ α : Fin m, -quadricMonomialWeightFor r (idx α).1 (idx α).2

/-- Unfolding formula for `AlgebraicGeometry.pluckerWeightFor` as a finite sum of negated
quadratic monomial weights. -/
theorem pluckerWeightFor_def {n m : ℕ} (r : Fin n → ℤ) (idx : Fin m → Fin n × Fin n) :
    pluckerWeightFor r idx = ∑ α : Fin m, -quadricMonomialWeightFor r (idx α).1 (idx α).2 := rfl

/-- The dual Plücker weight of the zero weight vector is $0$. -/
@[simp, grind =] theorem pluckerWeightFor_zero {n m : ℕ} (idx : Fin m → Fin n × Fin n) :
    pluckerWeightFor (0 : Fin n → ℤ) idx = 0 := by simp [pluckerWeightFor_def]

/-- Integer scalar homogeneity $W_{k \cdot r}(\iota) = k \cdot W_r(\iota)$ of `pluckerWeightFor`. -/
theorem pluckerWeightFor_smul {n m : ℕ} (k : ℤ) (r : Fin n → ℤ) (idx : Fin m → Fin n × Fin n) :
    pluckerWeightFor (k • r) idx = k * pluckerWeightFor r idx := by
  rw [pluckerWeightFor_def, pluckerWeightFor_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [quadricMonomialWeightFor_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Monomial weight $a r_k + b W_r(\iota)$ of $\mathcal{O}_X(a, b)$ at $k$ and $\iota$. -/
def oxMonomialWeightFor (a b : ℤ) (r : Fin 5 → ℤ) (k : Fin 5)
    (idx : Fin 3 → Fin 5 × Fin 5) : ℤ := a * r k + b * pluckerWeightFor r idx

/-- Evaluation formula $a r_k + b W_r(\iota)$ for `AlgebraicGeometry.oxMonomialWeightFor`. -/
@[simp, grind =] theorem oxMonomialWeightFor_apply (a b : ℤ) (r : Fin 5 → ℤ) (k : Fin 5)
    (idx : Fin 3 → Fin 5 × Fin 5) :
    oxMonomialWeightFor a b r k idx = a * r k + b * pluckerWeightFor r idx := rfl

/-- Pairing $\langle (\iota_1, \iota_2), r \rangle_{3,2} = 3 r_4 + W_r(\iota_1) + W_r(\iota_2)$ at
`AlgebraicGeometry.mvProjVertexSection` $4$ $R$ $4$ ($k = 4$). -/
def oxThreeTwoPairing (pair : (Fin 3 → Fin 5 × Fin 5) × (Fin 3 → Fin 5 × Fin 5))
    (r : Fin 5 → ℤ) : ℤ := 3 * r 4 + pluckerWeightFor r pair.1 + pluckerWeightFor r pair.2

/-- Unfolding formula for `AlgebraicGeometry.oxThreeTwoPairing` at $k = 4$. -/
theorem oxThreeTwoPairing_def (pair : (Fin 3 → Fin 5 × Fin 5) × (Fin 3 → Fin 5 × Fin 5))
    (r : Fin 5 → ℤ) : oxThreeTwoPairing pair r =
      3 * r 4 + pluckerWeightFor r pair.1 + pluckerWeightFor r pair.2 := rfl

/-- Diagonal `oxThreeTwoPairing` agrees with `oxMonomialWeightFor 3 2` at $k = 4$. -/
theorem oxThreeTwoPairing_diag (idx : Fin 3 → Fin 5 × Fin 5) (r : Fin 5 → ℤ) :
    oxThreeTwoPairing (idx, idx) r = oxMonomialWeightFor 3 2 r 4 idx := by
  rw [oxThreeTwoPairing_def, oxMonomialWeightFor_apply]; ring

/-- `AlgebraicGeometry.oxThreeTwoPairing` vanishes on the zero cocharacter weight. -/
@[simp, grind =]
theorem oxThreeTwoPairing_zero_right (pair : (Fin 3 → Fin 5 × Fin 5) × (Fin 3 → Fin 5 × Fin 5)) :
    oxThreeTwoPairing pair 0 = 0 := by simp [oxThreeTwoPairing_def]

/-- Integer scalar homogeneity of `oxThreeTwoPairing` in the cocharacter argument. -/
theorem oxThreeTwoPairing_smul_right (pair : (Fin 3 → Fin 5 × Fin 5) × (Fin 3 → Fin 5 × Fin 5))
    (k : ℤ) (r : Fin 5 → ℤ) : oxThreeTwoPairing pair (k • r) = k * oxThreeTwoPairing pair r := by
  rw [oxThreeTwoPairing_def, oxThreeTwoPairing_def, pluckerWeightFor_smul, pluckerWeightFor_smul,
    Pi.smul_apply, smul_eq_mul]; ring

end SLCocharactersAndPluckerWeights

/-! ### Test-curve pairings, flag-adapted Plücker bounds, and VGIT wall-crossing -/

section TestCurvesAndVGITWall

/-- Bundled $\mathbb{Z}$-linear test-curve intersection homomorphism $(a, b) \mapsto (8a, b)$. -/
def quadricNetTestCurveHom : (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ :=
  ((8 : ℤ) • LinearMap.fst ℤ ℤ ℤ).prod (LinearMap.snd ℤ ℤ ℤ)

/-- Definitional expansion of `AlgebraicGeometry.quadricNetTestCurveHom`. -/
theorem quadricNetTestCurveHom_def :
    quadricNetTestCurveHom = ((8 : ℤ) • LinearMap.fst ℤ ℤ ℤ).prod (LinearMap.snd ℤ ℤ ℤ) := rfl

/-- Evaluation formula $(a, b) \mapsto (8a, b)$ for `AlgebraicGeometry.quadricNetTestCurveHom`. -/
@[simp, grind =] theorem quadricNetTestCurveHom_apply (L : ℤ × ℤ) :
    quadricNetTestCurveHom L = (8 * L.1, L.2) := rfl

/-- `AlgebraicGeometry.quadricNetTestCurveHom` is injective. -/
theorem quadricNetTestCurveHom_injective : Function.Injective quadricNetTestCurveHom := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; simp only [quadricNetTestCurveHom_apply, Prod.mk.injEq] at h
  exact Prod.ext (mul_left_cancel₀ (by decide : (8 : ℤ) ≠ 0) h.1) h.2

/-- Membership in `LinearMap.range quadricNetTestCurveHom` holds iff $8 \mid p_1$. -/
theorem mem_range_quadricNetTestCurveHom_iff (p : ℤ × ℤ) :
    p ∈ LinearMap.range quadricNetTestCurveHom ↔ 8 ∣ p.1 := by
  refine ⟨?_, fun ⟨a, ha⟩ ↦ ⟨(a, p.2), Prod.ext ha.symm rfl⟩⟩
  rintro ⟨⟨a, _⟩, rfl⟩; exact ⟨a, rfl⟩

/-- Explicit recovery map $(p_1, p_2) \mapsto (p_1 / 8, p_2)$ via Euclidean integer division,
inverting `quadricNetTestCurveHom` on $\{p \in \mathbb{Z} \times \mathbb{Z} \mid 8 \mid p_1\}$. -/
def recoverFromTestCurvePairing (p : ℤ × ℤ) : ℤ × ℤ := (p.1 / 8, p.2)

/-- Unfolding formula $(p_1, p_2) \mapsto (p_1 / 8, p_2)$ for `recoverFromTestCurvePairing`. -/
theorem recoverFromTestCurvePairing_def (p : ℤ × ℤ) :
    recoverFromTestCurvePairing p = (p.1 / 8, p.2) := rfl

/-- `AlgebraicGeometry.recoverFromTestCurvePairing` recovers $(a, b)$ from $(8a, b)$. -/
@[simp, grind =] theorem recoverFromTestCurvePairing_mul_eight (a b : ℤ) :
    recoverFromTestCurvePairing (8 * a, b) = (a, b) :=
  Prod.ext (Int.mul_ediv_cancel_left a (by decide : (8 : ℤ) ≠ 0)) rfl

/-- Left-inverse identity for `recoverFromTestCurvePairing` on $\mathbb{Z} \times \mathbb{Z}$. -/
@[grind =] theorem recoverFromTestCurvePairing_quadricNetTestCurveHom (L : ℤ × ℤ) :
    recoverFromTestCurvePairing (quadricNetTestCurveHom L) = L := by
  rcases L with ⟨a, b⟩; rw [quadricNetTestCurveHom_apply, recoverFromTestCurvePairing_mul_eight]

/-- Right-inverse identity for `recoverFromTestCurvePairing` when $8 \mid p_1$. -/
theorem quadricNetTestCurveHom_recoverFromTestCurvePairing {p : ℤ × ℤ} (hp : 8 ∣ p.1) :
    quadricNetTestCurveHom (recoverFromTestCurvePairing p) = p := by
  rcases p with ⟨_, p₂⟩; rcases hp with ⟨a, rfl⟩
  rw [recoverFromTestCurvePairing_mul_eight, quadricNetTestCurveHom_apply]

/-- Flag-adapted Plücker condition $i_\alpha + j_\alpha \le 4 + \alpha$ at $p = [0:0:0:0:1]$. -/
def IsAdaptedPluckerIndex (idx : Fin 3 → Fin 5 × Fin 5) : Prop :=
  ∀ α : Fin 3, (idx α).1.val + (idx α).2.val ≤ 4 + α.val

/-- Definitional equality characterizing `AlgebraicGeometry.IsAdaptedPluckerIndex`. -/
theorem isAdaptedPluckerIndex_def (idx : Fin 3 → Fin 5 × Fin 5) :
    IsAdaptedPluckerIndex idx = ∀ α : Fin 3, (idx α).1.val + (idx α).2.val ≤ 4 + α.val := rfl

/-- A Plücker index triple $\iota$ is flag-adapted iff $i_\alpha + j_\alpha \le 4 + \alpha$ for
all $\alpha \in \mathrm{Fin}\,3$. -/
@[grind =] theorem isAdaptedPluckerIndex_iff (idx : Fin 3 → Fin 5 × Fin 5) :
    IsAdaptedPluckerIndex idx ↔ ∀ α : Fin 3, (idx α).1.val + (idx α).2.val ≤ 4 + α.val := Iff.rfl

/-- Decidability of `AlgebraicGeometry.IsAdaptedPluckerIndex`. -/
instance instDecidableIsAdaptedPluckerIndex (idx : Fin 3 → Fin 5 × Fin 5) :
    Decidable (IsAdaptedPluckerIndex idx) := Fintype.decidableForallFintype

/-- Negative witness: the constant Plücker index $(4, 4)$ is not flag-adapted. -/
theorem not_isAdaptedPluckerIndex_const_four :
    ¬ IsAdaptedPluckerIndex (fun _ : Fin 3 ↦ ((4 : Fin 5), (4 : Fin 5))) := by
  rw [isAdaptedPluckerIndex_iff]; decide

/-- Total index sum $\Sigma(\iota) = \sum_{\alpha=0}^2 (i_\alpha + j_\alpha)$ of $\iota$. -/
def pluckerIndexSum (idx : Fin 3 → Fin 5 × Fin 5) : ℕ :=
  ∑ α : Fin 3, ((idx α).1.val + (idx α).2.val)

/-- Unfolding formula for `AlgebraicGeometry.pluckerIndexSum` as a sum over `Fin 3`. -/
theorem pluckerIndexSum_def (idx : Fin 3 → Fin 5 × Fin 5) :
    pluckerIndexSum idx = ∑ α : Fin 3, ((idx α).1.val + (idx α).2.val) := rfl

/-- Explicit three-term expansion of `AlgebraicGeometry.pluckerIndexSum`. -/
theorem pluckerIndexSum_eq (idx : Fin 3 → Fin 5 × Fin 5) :
    pluckerIndexSum idx = ((idx 0).1.val + (idx 0).2.val) + ((idx 1).1.val + (idx 1).2.val) +
      ((idx 2).1.val + (idx 2).2.val) := by rw [pluckerIndexSum_def, Fin.sum_univ_three]

/-- Every flag-adapted Plücker index tuple satisfies $\Sigma(\iota) \le 15$. -/
theorem pluckerIndexSum_le_fifteen_of_adapted {idx : Fin 3 → Fin 5 × Fin 5}
    (h : IsAdaptedPluckerIndex idx) : pluckerIndexSum idx ≤ 15 := by
  rw [pluckerIndexSum_eq]; have := h 0; have := h 1; have := h 2; omega

/-- Standard $\mathrm{SL}_5$ cocharacter weight $w_0(k) = k - 2 = (-2, -1, 0, 1, 2)$. -/
def standardSL5Weight (k : Fin 5) : ℤ := (k.val : ℤ) - 2

/-- Evaluation formula $w_0(k) = k - 2$ for `AlgebraicGeometry.standardSL5Weight`. -/
theorem standardSL5Weight_def (k : Fin 5) : standardSL5Weight k = (k.val : ℤ) - 2 := rfl

/-- The standard $\mathrm{SL}_5$ cocharacter weight takes the value $2$ at coordinate $4$. -/
@[simp, grind =] theorem standardSL5Weight_four : standardSL5Weight 4 = 2 := rfl

/-- Positive witness: `standardSL5Weight` defines an $\mathrm{SL}_5$ cocharacter. -/
theorem isSLCochar_standardSL5Weight : IsSLCochar standardSL5Weight := by
  rw [isSLCochar_iff]; decide

/-- The standard weight vector $w_0$ is nonzero. -/
theorem standardSL5Weight_ne_zero : standardSL5Weight ≠ 0 := by
  intro h; have h4 : standardSL5Weight 4 = 0 := congrFun h 4; revert h4; decide

/-- Bundled cocharacter $w_0 \in \Lambda_{\mathrm{SL}_5}$ given by `standardSL5Weight`. -/
def standardSL5Cochar : slCocharSubgroup 5 := ⟨standardSL5Weight, isSLCochar_standardSL5Weight⟩

/-- Definitional expansion of `AlgebraicGeometry.standardSL5Cochar`. -/
theorem standardSL5Cochar_def :
    standardSL5Cochar = ⟨standardSL5Weight, isSLCochar_standardSL5Weight⟩ := rfl

/-- Coercing `AlgebraicGeometry.standardSL5Cochar` to `Fin 5 → ℤ` gives `standardSL5Weight`. -/
@[simp, grind =] theorem coe_standardSL5Cochar :
    (standardSL5Cochar : Fin 5 → ℤ) = standardSL5Weight := rfl

/-- `AlgebraicGeometry.standardSL5Cochar` is nonzero in `slCocharSubgroup 5`. -/
theorem standardSL5Cochar_ne_zero : standardSL5Cochar ≠ 0 :=
  fun h ↦ standardSL5Weight_ne_zero (congrArg Subtype.val h)

/-- The additive cocharacter subgroup $\Lambda_{\mathrm{SL}_5}$ is nontrivial. -/
scoped instance instNontrivialSLCocharSubgroupFive : Nontrivial (slCocharSubgroup 5) :=
  ⟨⟨standardSL5Cochar, 0, standardSL5Cochar_ne_zero⟩⟩

/-- Dual Plücker coordinate weight $W_{w_0}(\iota)$ under `standardSL5Weight`. -/
def pluckerCoordWeight (idx : Fin 3 → Fin 5 × Fin 5) : ℤ :=
  pluckerWeightFor standardSL5Weight idx

/-- Unfolding formula expressing `pluckerCoordWeight` via `pluckerWeightFor`. -/
theorem pluckerCoordWeight_def (idx : Fin 3 → Fin 5 × Fin 5) :
    pluckerCoordWeight idx = pluckerWeightFor standardSL5Weight idx := rfl

/-- Explicit identity $W_{w_0}(\iota) = 12 - \Sigma(\iota)$ for `pluckerCoordWeight`. -/
@[simp, grind =] theorem pluckerCoordWeight_eq (idx : Fin 3 → Fin 5 × Fin 5) :
    pluckerCoordWeight idx = 12 - (pluckerIndexSum idx : ℤ) := by
  rw [pluckerCoordWeight_def, pluckerWeightFor_def, Fin.sum_univ_three, pluckerIndexSum_eq]
  simp only [quadricMonomialWeightFor_apply, standardSL5Weight_def]; push_cast; ring

/-- Every flag-adapted Plücker index satisfies $W_{w_0}(\iota) \ge -3$. -/
theorem pluckerCoordWeight_ge_neg_three_of_adapted {idx : Fin 3 → Fin 5 × Fin 5}
    (h : IsAdaptedPluckerIndex idx) : -3 ≤ pluckerCoordWeight idx := by
  rw [pluckerCoordWeight_eq]; have := pluckerIndexSum_le_fifteen_of_adapted h; omega

/-- Monomial weight $\langle (\iota_1, \iota_2), w_0 \rangle_{3,2}$ at $p = [0:0:0:0:1]$. -/
def oxThreeTwoMonomialWeight (pair : (Fin 3 → Fin 5 × Fin 5) × (Fin 3 → Fin 5 × Fin 5)) : ℤ :=
  oxThreeTwoPairing pair standardSL5Weight

/-- Unfolding formula expressing `oxThreeTwoMonomialWeight` via `oxThreeTwoPairing`. -/
theorem oxThreeTwoMonomialWeight_def (pair : (Fin 3 → Fin 5 × Fin 5) × (Fin 3 → Fin 5 × Fin 5)) :
    oxThreeTwoMonomialWeight pair = oxThreeTwoPairing pair standardSL5Weight := rfl

/-- Diagonal $\mathcal{O}_X(3, 2)$ monomial weight formula under $w_0$. -/
theorem oxThreeTwoMonomialWeight_diag_eq (idx : Fin 3 → Fin 5 × Fin 5) :
    oxThreeTwoMonomialWeight (idx, idx) = 6 + 2 * (12 - (pluckerIndexSum idx : ℤ)) := by
  rw [oxThreeTwoMonomialWeight_def, oxThreeTwoPairing_diag, oxMonomialWeightFor_apply,
    standardSL5Weight_four, ← pluckerCoordWeight_def, pluckerCoordWeight_eq]; ring

/-- Flag-adapted Plücker pairs have nonnegative $\mathcal{O}_X(3, 2)$ weight under $w_0$. -/
theorem oxThreeTwoMonomialWeight_nonneg_of_adapted
    {pair : (Fin 3 → Fin 5 × Fin 5) × (Fin 3 → Fin 5 × Fin 5)}
    (h1 : IsAdaptedPluckerIndex pair.1) (h2 : IsAdaptedPluckerIndex pair.2) :
    0 ≤ oxThreeTwoMonomialWeight pair := by
  rw [oxThreeTwoMonomialWeight_def, oxThreeTwoPairing_def, standardSL5Weight_four,
    ← pluckerCoordWeight_def, ← pluckerCoordWeight_def]
  have := pluckerCoordWeight_ge_neg_three_of_adapted h1
  have := pluckerCoordWeight_ge_neg_three_of_adapted h2; omega

/-- Leading flag-adapted Plücker index tuple $\iota_0 = ((0, 4), (1, 4), (2, 4))$. -/
def leadingAdaptedPluckerIndex : Fin 3 → Fin 5 × Fin 5 := ![(0, 4), (1, 4), (2, 4)]

/-- Definitional expansion of `AlgebraicGeometry.leadingAdaptedPluckerIndex`. -/
theorem leadingAdaptedPluckerIndex_def : leadingAdaptedPluckerIndex = ![(0, 4), (1, 4), (2, 4)] :=
  rfl

/-- Positive witness: `leadingAdaptedPluckerIndex` is flag-adapted. -/
theorem isAdaptedPluckerIndex_leadingAdaptedPluckerIndex :
    IsAdaptedPluckerIndex leadingAdaptedPluckerIndex := by rw [isAdaptedPluckerIndex_iff]; decide

/-- The leading adapted Plücker index achieves the maximum index sum $\Sigma(\iota_0) = 15$. -/
@[simp, grind =] theorem pluckerIndexSum_leadingAdaptedPluckerIndex :
    pluckerIndexSum leadingAdaptedPluckerIndex = 15 := by decide

/-- The $\mathcal{O}_X(3, 2)$ monomial weight vanishes at $(\iota_0, \iota_0)$ under $w_0$. -/
@[simp, grind =] theorem oxThreeTwoMonomialWeight_leadingAdaptedPluckerIndex :
    oxThreeTwoMonomialWeight (leadingAdaptedPluckerIndex, leadingAdaptedPluckerIndex) = 0 := by
  rw [oxThreeTwoMonomialWeight_diag_eq, pluckerIndexSum_leadingAdaptedPluckerIndex]; decide

/-- Pairing $\langle (\iota_1, \iota_2), n w_0 \rangle_{3,2}$ along the ray $\mathbb{Z} w_0$. -/
def standardSL5RayPairing (pair : (Fin 3 → Fin 5 × Fin 5) × (Fin 3 → Fin 5 × Fin 5))
    (n : ℤ) : ℤ := oxThreeTwoPairing pair (n • standardSL5Weight)

/-- Unfolding formula expressing `standardSL5RayPairing` via `oxThreeTwoPairing`. -/
theorem standardSL5RayPairing_def
    (pair : (Fin 3 → Fin 5 × Fin 5) × (Fin 3 → Fin 5 × Fin 5)) (n : ℤ) :
    standardSL5RayPairing pair n = oxThreeTwoPairing pair (n • standardSL5Weight) := rfl

/-- Evaluation formula `standardSL5RayPairing pair n = n * oxThreeTwoMonomialWeight pair`. -/
@[simp, grind =] theorem standardSL5RayPairing_apply
    (pair : (Fin 3 → Fin 5 × Fin 5) × (Fin 3 → Fin 5 × Fin 5)) (n : ℤ) :
    standardSL5RayPairing pair n = n * oxThreeTwoMonomialWeight pair :=
  oxThreeTwoPairing_smul_right pair n standardSL5Weight

/-- No nonempty adapted support $S$ is pairing-stable under $\Lambda_{\mathrm{SL}_5}$. -/
theorem not_isPairingStable_oxThreeTwo_of_adapted
    {S : Finset ((Fin 3 → Fin 5 × Fin 5) × (Fin 3 → Fin 5 × Fin 5))} (hS : S.Nonempty)
    (hadapt : ∀ pair ∈ S, IsAdaptedPluckerIndex pair.1 ∧ IsAdaptedPluckerIndex pair.2) :
    ¬ IsPairingStable (fun pair (l : slCocharSubgroup 5) ↦ oxThreeTwoPairing pair l.1) S hS :=
  not_isPairingStable_of_nonneg hS standardSL5Cochar_ne_zero fun pair hpair ↦
    oxThreeTwoMonomialWeight_nonneg_of_adapted (hadapt pair hpair).1 (hadapt pair hpair).2

/-- No nonempty adapted support $S$ is pairing-stable for `standardSL5RayPairing`. -/
theorem not_isPairingStable_standardSL5Ray_of_adapted
    {S : Finset ((Fin 3 → Fin 5 × Fin 5) × (Fin 3 → Fin 5 × Fin 5))} (hS : S.Nonempty)
    (hadapt : ∀ pair ∈ S, IsAdaptedPluckerIndex pair.1 ∧ IsAdaptedPluckerIndex pair.2) :
    ¬ IsPairingStable standardSL5RayPairing S hS := by
  refine not_isPairingStable_of_nonneg hS (l := (1 : ℤ)) (by decide) fun pair hpair ↦ ?_
  rw [standardSL5RayPairing_apply, one_mul]
  exact oxThreeTwoMonomialWeight_nonneg_of_adapted (hadapt pair hpair).1 (hadapt pair hpair).2

/-- Support $\{(\iota_0, \iota_0)\}$ is pairing-semistable along $\mathbb{Z} w_0$. -/
theorem isPairingSemistable_leadingAdaptedPluckerIndex :
    IsPairingSemistable standardSL5RayPairing
      {(leadingAdaptedPluckerIndex, leadingAdaptedPluckerIndex)}
      (Finset.singleton_nonempty _) := fun n ↦ by
  rw [mumfordMinWeight_singleton, standardSL5RayPairing_apply,
    oxThreeTwoMonomialWeight_leadingAdaptedPluckerIndex, mul_zero]

/-- Support $\{(\iota_0, \iota_0)\}$ is strictly semistable along $\mathbb{Z} w_0$. -/
theorem isPairingStrictlySemistable_leadingAdaptedPluckerIndex :
    IsPairingStrictlySemistable standardSL5RayPairing
      {(leadingAdaptedPluckerIndex, leadingAdaptedPluckerIndex)}
      (Finset.singleton_nonempty _) := by
  refine ⟨isPairingSemistable_leadingAdaptedPluckerIndex,
    not_isPairingStable_standardSL5Ray_of_adapted (Finset.singleton_nonempty _) ?_⟩
  intro pair hpair; rw [Finset.mem_singleton] at hpair; rw [hpair]
  exact ⟨isAdaptedPluckerIndex_leadingAdaptedPluckerIndex,
    isAdaptedPluckerIndex_leadingAdaptedPluckerIndex⟩

/-- Perturbed VGIT weight $W_\varepsilon(\iota) = 3 w_0(4) + (2 - \varepsilon) W_{w_0}(\iota)$. -/
def vgitPerturbedWeight (ε : ℚ) (idx : Fin 3 → Fin 5 × Fin 5) : ℚ :=
  3 * (standardSL5Weight 4 : ℚ) + (2 - ε) * (pluckerCoordWeight idx : ℚ)

/-- Unfolding formula for `AlgebraicGeometry.vgitPerturbedWeight`. -/
theorem vgitPerturbedWeight_def (ε : ℚ) (idx : Fin 3 → Fin 5 × Fin 5) :
    vgitPerturbedWeight ε idx =
      3 * (standardSL5Weight 4 : ℚ) + (2 - ε) * (pluckerCoordWeight idx : ℚ) := rfl

/-- At `leadingAdaptedPluckerIndex`, the perturbed VGIT weight equals $3\varepsilon$. -/
@[simp, grind =] theorem vgitPerturbedWeight_leadingAdaptedPluckerIndex (ε : ℚ) :
    vgitPerturbedWeight ε leadingAdaptedPluckerIndex = 3 * ε := by
  rw [vgitPerturbedWeight_def, standardSL5Weight_four, pluckerCoordWeight_eq,
    pluckerIndexSum_leadingAdaptedPluckerIndex]; norm_num; ring

/-- The opposite weight vector $-w_0 = (2, 1, 0, -1, -2)$ defines an $\mathrm{SL}_5$ cocharacter. -/
theorem isSLCochar_neg_standardSL5Weight : IsSLCochar (-standardSL5Weight) :=
  isSLCochar_standardSL5Weight.neg

/-- For $\varepsilon > 0$, $-w_0$ has negative perturbed weight $-3\varepsilon < 0$ at $\iota_0$. -/
theorem neg_vgitPerturbedWeight_leadingAdaptedPluckerIndex_neg {ε : ℚ} (hε : 0 < ε) :
    -vgitPerturbedWeight ε leadingAdaptedPluckerIndex < 0 := by
  rw [vgitPerturbedWeight_leadingAdaptedPluckerIndex]; linarith

end TestCurvesAndVGITWall

/-! ### Flat-limit quadratic forms and centralizer torus representations -/

section FlatLimitQuadraticForms

/-- Third quadratic form $Q_3(x) = x_2 x_4 - x_3^2$ on $K^5$ in the flat-limit quadric net. -/
def flatLimitQ3 (K : Type*) [CommRing K] : QuadraticForm K (Fin 5 → K) :=
  QuadraticMap.linMulLin (LinearMap.proj 2) (LinearMap.proj 4) -
    QuadraticMap.linMulLin (LinearMap.proj 3) (LinearMap.proj 3)

/-- Definitional expansion of `AlgebraicGeometry.flatLimitQ3` in terms of `linMulLin`. -/
theorem flatLimitQ3_def (K : Type*) [CommRing K] : flatLimitQ3 K =
    QuadraticMap.linMulLin (LinearMap.proj 2) (LinearMap.proj 4) -
      QuadraticMap.linMulLin (LinearMap.proj 3) (LinearMap.proj 3) := rfl

/-- Evaluation formula $Q_3(x) = x_2 x_4 - x_3^2$ for `AlgebraicGeometry.flatLimitQ3`. -/
@[simp, grind =] theorem flatLimitQ3_apply {K : Type*} [CommRing K] (x : Fin 5 → K) :
    flatLimitQ3 K x = x 2 * x 4 - x 3 ^ 2 := by
  simp only [flatLimitQ3, sub_apply, QuadraticMap.linMulLin_apply, LinearMap.proj_apply, sq]

variable {K : Type*} [CommRing K]

/-- First quadratic form $Q_1(c)(x) = x_0 x_4 + c_0 x_1 x_3 + c_1 x_2^2$ on $K^5$. -/
def flatLimitQ1 (c : Fin 3 → K) : QuadraticForm K (Fin 5 → K) :=
  QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 4) +
    c 0 • QuadraticMap.linMulLin (LinearMap.proj 1) (LinearMap.proj 3) +
    c 1 • QuadraticMap.linMulLin (LinearMap.proj 2) (LinearMap.proj 2)

/-- Definitional expansion of `AlgebraicGeometry.flatLimitQ1` in terms of `linMulLin`. -/
theorem flatLimitQ1_def (c : Fin 3 → K) : flatLimitQ1 c =
    QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 4) +
      c 0 • QuadraticMap.linMulLin (LinearMap.proj 1) (LinearMap.proj 3) +
      c 1 • QuadraticMap.linMulLin (LinearMap.proj 2) (LinearMap.proj 2) := rfl

/-- Evaluation formula $Q_1(c)(x) = x_0 x_4 + c_0 x_1 x_3 + c_1 x_2^2$ for `flatLimitQ1`. -/
@[simp, grind =] theorem flatLimitQ1_apply (c : Fin 3 → K) (x : Fin 5 → K) :
    flatLimitQ1 c x = x 0 * x 4 + c 0 * x 1 * x 3 + c 1 * x 2 ^ 2 := by
  simp only [flatLimitQ1, add_apply, smul_apply, QuadraticMap.linMulLin_apply,
    LinearMap.proj_apply, smul_eq_mul, sq]; ring

/-- Second quadratic form $Q_2(c)(x) = x_1 x_4 + c_2 x_2 x_3$ on $K^5$. -/
def flatLimitQ2 (c : Fin 3 → K) : QuadraticForm K (Fin 5 → K) :=
  QuadraticMap.linMulLin (LinearMap.proj 1) (LinearMap.proj 4) +
    c 2 • QuadraticMap.linMulLin (LinearMap.proj 2) (LinearMap.proj 3)

/-- Definitional expansion of `AlgebraicGeometry.flatLimitQ2` in terms of `linMulLin`. -/
theorem flatLimitQ2_def (c : Fin 3 → K) : flatLimitQ2 c =
    QuadraticMap.linMulLin (LinearMap.proj 1) (LinearMap.proj 4) +
      c 2 • QuadraticMap.linMulLin (LinearMap.proj 2) (LinearMap.proj 3) := rfl

/-- Evaluation formula $Q_2(c)(x) = x_1 x_4 + c_2 x_2 x_3$ for `flatLimitQ2`. -/
@[simp, grind =] theorem flatLimitQ2_apply (c : Fin 3 → K) (x : Fin 5 → K) :
    flatLimitQ2 c x = x 1 * x 4 + c 2 * x 2 * x 3 := by
  simp only [flatLimitQ2, add_apply, smul_apply, QuadraticMap.linMulLin_apply,
    LinearMap.proj_apply, smul_eq_mul]; ring

/-- Unit tuple $(\alpha^{-1}, \alpha, \beta, 1, \beta^{-1})$ of the centralizer torus. -/
def centralizerTorusUnits (g : Kˣ × Kˣ) : Fin 5 → Kˣ := ![g.1⁻¹, g.1, g.2, 1, g.2⁻¹]

/-- Definitional expansion of `AlgebraicGeometry.centralizerTorusUnits`. -/
theorem centralizerTorusUnits_def (g : Kˣ × Kˣ) :
    centralizerTorusUnits g = ![g.1⁻¹, g.1, g.2, 1, g.2⁻¹] := rfl

/-- Zeroth entry $\alpha^{-1}$ of `AlgebraicGeometry.centralizerTorusUnits`. -/
@[simp, grind =] theorem centralizerTorusUnits_zero (g : Kˣ × Kˣ) :
    centralizerTorusUnits g 0 = g.1⁻¹ := rfl

/-- First entry $\alpha$ of `AlgebraicGeometry.centralizerTorusUnits`. -/
@[simp, grind =] theorem centralizerTorusUnits_one_idx (g : Kˣ × Kˣ) :
    centralizerTorusUnits g 1 = g.1 := rfl

/-- Second entry $\beta$ of `AlgebraicGeometry.centralizerTorusUnits`. -/
@[simp, grind =] theorem centralizerTorusUnits_two (g : Kˣ × Kˣ) :
    centralizerTorusUnits g 2 = g.2 := rfl

/-- Third entry $1$ of `AlgebraicGeometry.centralizerTorusUnits`. -/
@[simp, grind =] theorem centralizerTorusUnits_three (g : Kˣ × Kˣ) :
    centralizerTorusUnits g 3 = 1 := rfl

/-- Fourth entry $\beta^{-1}$ of `AlgebraicGeometry.centralizerTorusUnits`. -/
@[simp, grind =] theorem centralizerTorusUnits_four (g : Kˣ × Kˣ) :
    centralizerTorusUnits g 4 = g.2⁻¹ := rfl

/-- `AlgebraicGeometry.centralizerTorusUnits` sends the identity $(1, 1)$ to $1$. -/
@[simp, grind =] theorem centralizerTorusUnits_one : centralizerTorusUnits (1 : Kˣ × Kˣ) = 1 := by
  ext i; fin_cases i <;> simp

/-- Pointwise multiplicativity of `AlgebraicGeometry.centralizerTorusUnits`. -/
theorem centralizerTorusUnits_mul (g h : Kˣ × Kˣ) :
    centralizerTorusUnits (g * h) = centralizerTorusUnits g * centralizerTorusUnits h := by
  ext i; fin_cases i <;> simp [mul_inv_rev, mul_comm]

/-- Diagonal entries $(\alpha^{-1}, \alpha, \beta, 1, \beta^{-1})$ of the centralizer torus. -/
def centralizerTorusDiag (g : Kˣ × Kˣ) : Fin 5 → K := fun i ↦ (centralizerTorusUnits g i : K)

/-- Definitional expansion of `AlgebraicGeometry.centralizerTorusDiag`. -/
theorem centralizerTorusDiag_def (g : Kˣ × Kˣ) :
    centralizerTorusDiag g = fun i ↦ (centralizerTorusUnits g i : K) := rfl

/-- Coordinatewise coercion formula for `AlgebraicGeometry.centralizerTorusDiag`. -/
@[simp, grind =] theorem centralizerTorusDiag_apply (g : Kˣ × Kˣ) (i : Fin 5) :
    centralizerTorusDiag g i = (centralizerTorusUnits g i : K) := rfl

/-- `AlgebraicGeometry.centralizerTorusDiag` sends $(1, 1)$ to the constant-$1$ tuple. -/
@[simp, grind =] theorem centralizerTorusDiag_one :
    centralizerTorusDiag (1 : Kˣ × Kˣ) = fun _ ↦ 1 := by ext i; simp

/-- Pointwise multiplicativity of `AlgebraicGeometry.centralizerTorusDiag`. -/
theorem centralizerTorusDiag_mul (g h : Kˣ × Kˣ) :
    centralizerTorusDiag (g * h) = fun i ↦ centralizerTorusDiag g i * centralizerTorusDiag h i := by
  ext i; simp [centralizerTorusUnits_mul]

/-- The diagonal matrix associated to `centralizerTorusDiag` has determinant $1$. -/
theorem det_diagonal_centralizerTorusDiag (g : Kˣ × Kˣ) :
    (Matrix.diagonal (centralizerTorusDiag g)).det = 1 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_five]
  simp only [centralizerTorusDiag_apply, centralizerTorusUnits_zero, centralizerTorusUnits_one_idx,
    centralizerTorusUnits_two, centralizerTorusUnits_three, centralizerTorusUnits_four,
    Units.val_one]
  linear_combination ((g.2 : K) * (↑g.2⁻¹ : K)) * Units.inv_mul g.1 + Units.mul_inv g.2

/-- Centralizer torus embedding $K^\times \times K^\times \to \mathrm{SL}_5(K)$. -/
def centralizerTorusSL5 : Kˣ × Kˣ →* Matrix.SpecialLinearGroup (Fin 5) K where
  toFun g := ⟨Matrix.diagonal (centralizerTorusDiag g), det_diagonal_centralizerTorusDiag g⟩
  map_one' := by ext i j; simp [Matrix.one_apply]
  map_mul' g h := Subtype.ext <| by
    change Matrix.diagonal (centralizerTorusDiag (g * h)) =
      Matrix.diagonal (centralizerTorusDiag g) * Matrix.diagonal (centralizerTorusDiag h)
    rw [centralizerTorusDiag_mul, Matrix.diagonal_mul_diagonal]

/-- Definitional expansion of `AlgebraicGeometry.centralizerTorusSL5` as a diagonal matrix. -/
theorem centralizerTorusSL5_def (g : Kˣ × Kˣ) : centralizerTorusSL5 g =
    ⟨Matrix.diagonal (centralizerTorusDiag g), det_diagonal_centralizerTorusDiag g⟩ := rfl

/-- Underlying matrix of `AlgebraicGeometry.centralizerTorusSL5 g` is `Matrix.diagonal`. -/
@[simp, grind =] theorem coe_centralizerTorusSL5 (g : Kˣ × Kˣ) :
    (centralizerTorusSL5 g : Matrix (Fin 5) (Fin 5) K) =
      Matrix.diagonal (centralizerTorusDiag g) := rfl

/-- Coordinatewise action of `AlgebraicGeometry.centralizerTorusSL5` on $K^5$. -/
@[simp, grind =] theorem centralizerTorusSL5_smul_apply (g : Kˣ × Kˣ) (x : Fin 5 → K) (i : Fin 5) :
    (centralizerTorusSL5 g • x) i = centralizerTorusDiag g i * x i := by
  rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, coe_centralizerTorusSL5,
    Matrix.mulVec_diagonal]

/-- Representation $K^\times \times K^\times \to \mathrm{End}_K(K^5)$ from `centralizerTorusSL5`. -/
def centralizerTorusEnd : Kˣ × Kˣ →* Module.End K (Fin 5 → K) :=
  (DistribMulAction.toModuleEnd K (Fin 5 → K)).comp centralizerTorusSL5

/-- Definitional expansion of `AlgebraicGeometry.centralizerTorusEnd`. -/
theorem centralizerTorusEnd_def : (centralizerTorusEnd : Kˣ × Kˣ →* Module.End K (Fin 5 → K)) =
    (DistribMulAction.toModuleEnd K (Fin 5 → K)).comp centralizerTorusSL5 := rfl

/-- Coordinatewise evaluation of `AlgebraicGeometry.centralizerTorusEnd` on $K^5$. -/
@[simp, grind =] theorem centralizerTorusEnd_apply (g : Kˣ × Kˣ) (x : Fin 5 → K) (i : Fin 5) :
    centralizerTorusEnd g x i = centralizerTorusDiag g i * x i :=
  centralizerTorusSL5_smul_apply g x i

/-- Diagonal scaling action of $K^\times \times K^\times$ on `Fin 3 → K` by `LinearEquiv`. -/
def centralizerTorusCoeffRep : Kˣ × Kˣ →* ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) where
  toFun g := LinearEquiv.piCongrRight fun i ↦
    DistribMulAction.toLinearEquiv K K (![g.1 ^ 2 * g.2, g.1 * g.2 ^ 3, g.1⁻¹ * g.2 ^ 2] i)
  map_one' := by ext c i; fin_cases i <;> simp
  map_mul' g h := by
    ext c i
    fin_cases i <;> simp [Units.smul_def, mul_inv_rev] <;> ring

/-- Explicit tuple formula for `AlgebraicGeometry.centralizerTorusCoeffRep`. -/
theorem centralizerTorusCoeffRep_def (g : Kˣ × Kˣ) (c : Fin 3 → K) :
    centralizerTorusCoeffRep g c = ![(g.1 : K) ^ 2 * (g.2 : K) * c 0,
      (g.1 : K) * (g.2 : K) ^ 3 * c 1, (↑g.1⁻¹ : K) * (g.2 : K) ^ 2 * c 2] := by
  ext i; fin_cases i <;> simp [centralizerTorusCoeffRep, Units.smul_def]

/-- Zeroth coordinate $\alpha^2 \beta c_0$ of `AlgebraicGeometry.centralizerTorusCoeffRep`. -/
@[simp, grind =] theorem centralizerTorusCoeffRep_apply_zero (g : Kˣ × Kˣ) (c : Fin 3 → K) :
    centralizerTorusCoeffRep g c 0 = (g.1 : K) ^ 2 * (g.2 : K) * c 0 := by
  rw [centralizerTorusCoeffRep_def]; rfl

/-- First coordinate $\alpha \beta^3 c_1$ of `AlgebraicGeometry.centralizerTorusCoeffRep`. -/
@[simp, grind =] theorem centralizerTorusCoeffRep_apply_one (g : Kˣ × Kˣ) (c : Fin 3 → K) :
    centralizerTorusCoeffRep g c 1 = (g.1 : K) * (g.2 : K) ^ 3 * c 1 := by
  rw [centralizerTorusCoeffRep_def]; rfl

/-- Second coordinate $\alpha^{-1} \beta^2 c_2$ of `AlgebraicGeometry.centralizerTorusCoeffRep`. -/
@[simp, grind =] theorem centralizerTorusCoeffRep_apply_two (g : Kˣ × Kˣ) (c : Fin 3 → K) :
    centralizerTorusCoeffRep g c 2 = (↑g.1⁻¹ : K) * (g.2 : K) ^ 2 * c 2 := by
  rw [centralizerTorusCoeffRep_def]; rfl

/-- `MulAction` of $K^\times \times K^\times$ on `Fin 3 → K` via `centralizerTorusCoeffRep`. -/
@[instance_reducible]
def centralizerTorusCoeffMulAction : MulAction (Kˣ × Kˣ) (Fin 3 → K) :=
  MulAction.compHom (Fin 3 → K) centralizerTorusCoeffRep

/-- Definitional expansion of `AlgebraicGeometry.centralizerTorusCoeffMulAction`. -/
theorem centralizerTorusCoeffMulAction_def :
    (centralizerTorusCoeffMulAction : MulAction (Kˣ × Kˣ) (Fin 3 → K)) =
      MulAction.compHom (Fin 3 → K) centralizerTorusCoeffRep := rfl

/-- Scalar multiplication under `centralizerTorusCoeffMulAction` equals
`centralizerTorusCoeffRep`. -/
theorem centralizerTorusCoeffSMul_eq (g : Kˣ × Kˣ) (c : Fin 3 → K) :
    let := centralizerTorusCoeffMulAction (K := K); g • c = centralizerTorusCoeffRep g c := rfl

/-- Equivariance $\alpha \beta (Q_1(c) \circ T_g) = Q_1(g \cdot c)$ of `flatLimitQ1`. -/
theorem flatLimitQ1_comp_centralizerTorusEnd (g : Kˣ × Kˣ) (c : Fin 3 → K) :
    ((g.1 : K) * (g.2 : K)) • (flatLimitQ1 c).comp (centralizerTorusEnd g) =
      flatLimitQ1 (centralizerTorusCoeffRep g c) := by
  ext x; simp only [smul_apply, QuadraticMap.comp_apply, smul_eq_mul, flatLimitQ1_apply,
    centralizerTorusEnd_apply, centralizerTorusDiag_apply, centralizerTorusUnits_zero,
    centralizerTorusUnits_one_idx, centralizerTorusUnits_two, centralizerTorusUnits_three,
    centralizerTorusUnits_four, Units.val_one, one_mul, centralizerTorusCoeffRep_apply_zero,
    centralizerTorusCoeffRep_apply_one]
  linear_combination ((g.2 : K) * (↑g.2⁻¹ : K) * x 0 * x 4) * Units.mul_inv g.1 +
    (x 0 * x 4) * Units.mul_inv g.2

/-- Equivariance $\alpha^{-1} \beta (Q_2(c) \circ T_g) = Q_2(g \cdot c)$ of `flatLimitQ2`. -/
theorem flatLimitQ2_comp_centralizerTorusEnd (g : Kˣ × Kˣ) (c : Fin 3 → K) :
    ((↑g.1⁻¹ : K) * (g.2 : K)) • (flatLimitQ2 c).comp (centralizerTorusEnd g) =
      flatLimitQ2 (centralizerTorusCoeffRep g c) := by
  ext x; simp only [smul_apply, QuadraticMap.comp_apply, smul_eq_mul, flatLimitQ2_apply,
    centralizerTorusEnd_apply, centralizerTorusDiag_apply, centralizerTorusUnits_one_idx,
    centralizerTorusUnits_two, centralizerTorusUnits_three, centralizerTorusUnits_four,
    Units.val_one, one_mul, centralizerTorusCoeffRep_apply_two]
  linear_combination ((g.2 : K) * (↑g.2⁻¹ : K) * x 1 * x 4) * Units.inv_mul g.1 +
    (x 1 * x 4) * Units.mul_inv g.2

/-- Invariance $Q_3 \circ T_g = Q_3$ under `centralizerTorusEnd`. -/
theorem flatLimitQ3_comp_centralizerTorusEnd (g : Kˣ × Kˣ) :
    (flatLimitQ3 K).comp (centralizerTorusEnd g) = flatLimitQ3 K := by
  ext x; simp only [QuadraticMap.comp_apply, flatLimitQ3_apply, centralizerTorusEnd_apply,
    centralizerTorusDiag_apply, centralizerTorusUnits_two, centralizerTorusUnits_three,
    centralizerTorusUnits_four, Units.val_one, one_mul]
  linear_combination (x 2 * x 4) * Units.mul_inv g.2

end FlatLimitQuadraticForms

/-! ### Scheme-theoretic flat-limit quadric net locus on $\mathbb{P}^4_K$ -/

section SchemeFlatLimitLocus

/-- Third homogeneous degree-$2$ polynomial $P_3 = X_2 X_4 - X_3^2 \in K[X_0, \dots, X_4]$. -/
noncomputable def flatLimitPolyQ3 (K : Type*) [CommRing K] : MvPolynomial (Fin 5) K :=
  X 2 * X 4 - X 3 ^ 2

/-- Definitional expansion $P_3 = X_2 X_4 - X_3^2$ of `AlgebraicGeometry.flatLimitPolyQ3`. -/
theorem flatLimitPolyQ3_def (K : Type*) [CommRing K] : flatLimitPolyQ3 K = X 2 * X 4 - X 3 ^ 2 :=
  rfl

/-- Evaluating `AlgebraicGeometry.flatLimitPolyQ3 K` at $x$ recovers `flatLimitQ3 K x`. -/
@[simp, grind =] theorem eval_flatLimitPolyQ3 {K : Type*} [CommRing K] (x : Fin 5 → K) :
    eval x (flatLimitPolyQ3 K) = flatLimitQ3 K x := by simp [flatLimitPolyQ3]

/-- `AlgebraicGeometry.flatLimitPolyQ3` is homogeneous of total degree $2$. -/
theorem isHomogeneous_flatLimitPolyQ3 (K : Type*) [CommRing K] :
    (flatLimitPolyQ3 K).IsHomogeneous 2 :=
  ((isHomogeneous_X K 2).mul (isHomogeneous_X K 4)).sub (isHomogeneous_X_pow 3 2)

variable {K : Type u} [CommRing K]

/-- First homogeneous degree-$2$ polynomial $P_1(c) = X_0 X_4 + c_0 X_1 X_3 + c_1 X_2^2$. -/
noncomputable def flatLimitPolyQ1 (c : Fin 3 → K) : MvPolynomial (Fin 5) K :=
  X 0 * X 4 + C (c 0) * X 1 * X 3 + C (c 1) * X 2 ^ 2

/-- Definitional expansion $P_1(c) = X_0 X_4 + c_0 X_1 X_3 + c_1 X_2^2$ of `flatLimitPolyQ1`. -/
theorem flatLimitPolyQ1_def (c : Fin 3 → K) :
    flatLimitPolyQ1 c = X 0 * X 4 + C (c 0) * X 1 * X 3 + C (c 1) * X 2 ^ 2 := rfl

/-- Evaluating `AlgebraicGeometry.flatLimitPolyQ1 c` at $x$ recovers `flatLimitQ1 c x`. -/
@[simp, grind =] theorem eval_flatLimitPolyQ1 (c : Fin 3 → K) (x : Fin 5 → K) :
    eval x (flatLimitPolyQ1 c) = flatLimitQ1 c x := by simp [flatLimitPolyQ1]

/-- `AlgebraicGeometry.flatLimitPolyQ1` is homogeneous of total degree $2$. -/
theorem isHomogeneous_flatLimitPolyQ1 (c : Fin 3 → K) : (flatLimitPolyQ1 c).IsHomogeneous 2 := by
  rw [flatLimitPolyQ1_def]
  have h13 : (C (c 0) * X 1 * X 3 : MvPolynomial (Fin 5) K).IsHomogeneous 2 := by
    rw [mul_assoc]; exact ((isHomogeneous_X K 1).mul (isHomogeneous_X K 3)).C_mul (c 0)
  exact (((isHomogeneous_X K 0).mul (isHomogeneous_X K 4)).add h13).add
    (isHomogeneous_C_mul_X_pow (c 1) 2 2)

/-- Second homogeneous degree-$2$ polynomial $P_2(c) = X_1 X_4 + c_2 X_2 X_3$. -/
noncomputable def flatLimitPolyQ2 (c : Fin 3 → K) : MvPolynomial (Fin 5) K :=
  X 1 * X 4 + C (c 2) * X 2 * X 3

/-- Definitional expansion $P_2(c) = X_1 X_4 + c_2 X_2 X_3$ of `flatLimitPolyQ2`. -/
theorem flatLimitPolyQ2_def (c : Fin 3 → K) : flatLimitPolyQ2 c = X 1 * X 4 + C (c 2) * X 2 * X 3 :=
  rfl

/-- Evaluating `AlgebraicGeometry.flatLimitPolyQ2 c` at $x$ recovers `flatLimitQ2 c x`. -/
@[simp, grind =] theorem eval_flatLimitPolyQ2 (c : Fin 3 → K) (x : Fin 5 → K) :
    eval x (flatLimitPolyQ2 c) = flatLimitQ2 c x := by simp [flatLimitPolyQ2]

/-- `AlgebraicGeometry.flatLimitPolyQ2` is homogeneous of total degree $2$. -/
theorem isHomogeneous_flatLimitPolyQ2 (c : Fin 3 → K) : (flatLimitPolyQ2 c).IsHomogeneous 2 := by
  rw [flatLimitPolyQ2_def]
  have h23 : (C (c 2) * X 2 * X 3 : MvPolynomial (Fin 5) K).IsHomogeneous 2 := by
    rw [mul_assoc]; exact ((isHomogeneous_X K 2).mul (isHomogeneous_X K 3)).C_mul (c 2)
  exact ((isHomogeneous_X K 1).mul (isHomogeneous_X K 4)).add h23

/-- Homogeneous ideal in $K[X_0, \dots, X_4]$ generated by $P_1(c), P_2(c), P_3$. -/
noncomputable def flatLimitNetIdeal (c : Fin 3 → K) :
    HomogeneousIdeal (homogeneousSubmodule (Fin 5) K) where
  toSubmodule := Ideal.span ({flatLimitPolyQ1 c, flatLimitPolyQ2 c, flatLimitPolyQ3 K} :
    Set (MvPolynomial (Fin 5) K))
  is_homogeneous' := by
    refine Ideal.homogeneous_span (homogeneousSubmodule (Fin 5) K) _ ?_
    rintro p (rfl | rfl | rfl)
    · exact ⟨2, (mem_homogeneousSubmodule 2 _).mpr (isHomogeneous_flatLimitPolyQ1 c)⟩
    · exact ⟨2, (mem_homogeneousSubmodule 2 _).mpr (isHomogeneous_flatLimitPolyQ2 c)⟩
    · exact ⟨2, (mem_homogeneousSubmodule 2 _).mpr (isHomogeneous_flatLimitPolyQ3 K)⟩

/-- Underlying ideal of `AlgebraicGeometry.flatLimitNetIdeal c` generated by $P_1(c), P_2(c),
P_3$. -/
theorem flatLimitNetIdeal_toIdeal (c : Fin 3 → K) : (flatLimitNetIdeal c).toIdeal =
    Ideal.span ({flatLimitPolyQ1 c, flatLimitPolyQ2 c, flatLimitPolyQ3 K} :
      Set (MvPolynomial (Fin 5) K)) := rfl

/-- Zariski-closed locus $V_+(P_1(c), P_2(c), P_3)$ in `MvProjSpace 4 K`. -/
noncomputable def flatLimitZeroLocus (c : Fin 3 → K) : Set (MvProjSpace 4 K) :=
  ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin 5) K)
    ({flatLimitPolyQ1 c, flatLimitPolyQ2 c, flatLimitPolyQ3 K} : Set (MvPolynomial (Fin 5) K))

/-- Definitional expansion of `AlgebraicGeometry.flatLimitZeroLocus c`. -/
theorem flatLimitZeroLocus_def (c : Fin 3 → K) : flatLimitZeroLocus c =
    ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin 5) K)
      ({flatLimitPolyQ1 c, flatLimitPolyQ2 c, flatLimitPolyQ3 K} :
        Set (MvPolynomial (Fin 5) K)) := rfl

/-- `flatLimitZeroLocus` coincides with the projective zero locus of `flatLimitNetIdeal`. -/
theorem flatLimitZeroLocus_eq_zeroLocus_ideal (c : Fin 3 → K) : flatLimitZeroLocus c =
    ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin 5) K)
      ((flatLimitNetIdeal c : HomogeneousIdeal (homogeneousSubmodule (Fin 5) K)) :
        Set (MvPolynomial (Fin 5) K)) := by
  rw [flatLimitZeroLocus_def, ← ProjectiveSpectrum.zeroLocus_span, ← flatLimitNetIdeal_toIdeal]; rfl

/-- `AlgebraicGeometry.flatLimitZeroLocus` is Zariski-closed in $\mathbb{P}^4_K$. -/
theorem isClosed_flatLimitZeroLocus (c : Fin 3 → K) : IsClosed (flatLimitZeroLocus c) :=
  ProjectiveSpectrum.isClosed_zeroLocus (homogeneousSubmodule (Fin 5) K) _

private lemma C_unit_mul_inv (u : Kˣ) :
    (C (u : K) : MvPolynomial (Fin 5) K) * C (↑u⁻¹ : K) = 1 := by
  rw [← C_mul, Units.mul_inv, C_1]

/-- Equivariance of `flatLimitPolyQ1` under `mvDiagScaleGradedHom (centralizerTorusUnits g)`. -/
theorem mvDiagScaleGradedHom_flatLimitPolyQ1 (g : Kˣ × Kˣ) (c : Fin 3 → K) :
    C ((g.1 : K) * (g.2 : K)) * mvDiagScaleGradedHom (centralizerTorusUnits g) (flatLimitPolyQ1 c) =
      flatLimitPolyQ1 (centralizerTorusCoeffRep g c) := by
  simp only [flatLimitPolyQ1_def, map_add, map_mul, map_pow, mvDiagScaleGradedHom_C,
    mvDiagScaleGradedHom_X, centralizerTorusUnits_zero, centralizerTorusUnits_one_idx,
    centralizerTorusUnits_two, centralizerTorusUnits_three, centralizerTorusUnits_four,
    Units.val_one, C_1, centralizerTorusCoeffRep_apply_zero, centralizerTorusCoeffRep_apply_one]
  linear_combination (C (g.2 : K) * C (↑g.2⁻¹ : K) * X 0 * X 4) * C_unit_mul_inv g.1 +
    (X 0 * X 4) * C_unit_mul_inv g.2

/-- Equivariance of `flatLimitPolyQ2` under `mvDiagScaleGradedHom (centralizerTorusUnits g)`. -/
theorem mvDiagScaleGradedHom_flatLimitPolyQ2 (g : Kˣ × Kˣ) (c : Fin 3 → K) :
    C ((↑g.1⁻¹ : K) * (g.2 : K)) *
        mvDiagScaleGradedHom (centralizerTorusUnits g) (flatLimitPolyQ2 c) =
      flatLimitPolyQ2 (centralizerTorusCoeffRep g c) := by
  simp only [flatLimitPolyQ2_def, map_add, map_mul, map_pow, mvDiagScaleGradedHom_C,
    mvDiagScaleGradedHom_X, centralizerTorusUnits_one_idx, centralizerTorusUnits_two,
    centralizerTorusUnits_three, centralizerTorusUnits_four, Units.val_one, C_1,
    centralizerTorusCoeffRep_apply_two]
  linear_combination (C (g.2 : K) * C (↑g.2⁻¹ : K) * X 1 * X 4) * C_unit_mul_inv g.1⁻¹ +
    (X 1 * X 4) * C_unit_mul_inv g.2

/-- Invariance of `flatLimitPolyQ3` under `mvDiagScaleGradedHom (centralizerTorusUnits g)`. -/
@[simp, grind =] theorem mvDiagScaleGradedHom_flatLimitPolyQ3 (g : Kˣ × Kˣ) :
    mvDiagScaleGradedHom (centralizerTorusUnits g) (flatLimitPolyQ3 K) = flatLimitPolyQ3 K := by
  simp only [flatLimitPolyQ3_def, map_sub, map_mul, map_pow, mvDiagScaleGradedHom_X,
    centralizerTorusUnits_two, centralizerTorusUnits_three, centralizerTorusUnits_four,
    Units.val_one, C_1]
  linear_combination (X 2 * X 4) * C_unit_mul_inv g.2

/-- Contravariant morphism $\Phi_g : \mathbb{P}^4_K \to \mathbb{P}^4_K$ via `mvProjDiagMap`. -/
noncomputable def centralizerTorusProjMap (g : Kˣ × Kˣ) : MvProjSpace 4 K ⟶ MvProjSpace 4 K :=
  mvProjDiagMap (centralizerTorusUnits g)

/-- Definitional expansion of `AlgebraicGeometry.centralizerTorusProjMap` via `mvProjDiagMap`. -/
theorem centralizerTorusProjMap_def (g : Kˣ × Kˣ) :
    centralizerTorusProjMap g = mvProjDiagMap (centralizerTorusUnits g) := rfl

/-- `centralizerTorusProjMap` sends the identity $(1, 1)$ to $\mathrm{id}_{\mathbb{P}^4_K}$. -/
@[simp, grind =] theorem centralizerTorusProjMap_one :
    centralizerTorusProjMap (1 : Kˣ × Kˣ) = 𝟙 (MvProjSpace 4 K) := by
  rw [centralizerTorusProjMap_def, centralizerTorusUnits_one, mvProjDiagMap_one]

/-- Contravariant functoriality of `centralizerTorusProjMap` in diagram order `≫`. -/
theorem centralizerTorusProjMap_mul (g h : Kˣ × Kˣ) :
    centralizerTorusProjMap (g * h) = centralizerTorusProjMap g ≫ centralizerTorusProjMap h := by
  rw [centralizerTorusProjMap_def, centralizerTorusProjMap_def, centralizerTorusProjMap_def,
    centralizerTorusUnits_mul, mvProjDiagMap_mul]

/-- `centralizerTorusProjMap` commutes with `mvProjToSpec 4 K`. -/
@[reassoc (attr := simp), grind =] theorem centralizerTorusProjMap_toSpec (g : Kˣ × Kˣ) :
    centralizerTorusProjMap g ≫ mvProjToSpec 4 K = mvProjToSpec 4 K :=
  mvProjDiagMap_toSpec (centralizerTorusUnits g)

/-- Scheme automorphism $\mathbb{P}^4_K \cong \mathbb{P}^4_K$ via `mvProjDiagIso`. -/
noncomputable def centralizerTorusProjIso (g : Kˣ × Kˣ) : MvProjSpace 4 K ≅ MvProjSpace 4 K :=
  mvProjDiagIso (centralizerTorusUnits g)

/-- Definitional expansion of `AlgebraicGeometry.centralizerTorusProjIso` via `mvProjDiagIso`. -/
theorem centralizerTorusProjIso_def (g : Kˣ × Kˣ) :
    centralizerTorusProjIso g = mvProjDiagIso (centralizerTorusUnits g) := rfl

/-- Forward morphism of `AlgebraicGeometry.centralizerTorusProjIso` is
`centralizerTorusProjMap`. -/
@[simp, grind =] theorem centralizerTorusProjIso_hom (g : Kˣ × Kˣ) :
    (centralizerTorusProjIso g).hom = centralizerTorusProjMap g := by
  rw [centralizerTorusProjIso_def, mvProjDiagIso_hom, centralizerTorusProjMap_def]

/-- Inverse morphism of `AlgebraicGeometry.centralizerTorusProjIso g` via inverse scaling. -/
@[simp, grind =] theorem centralizerTorusProjIso_inv (g : Kˣ × Kˣ) :
    (centralizerTorusProjIso g).inv = mvProjDiagMap (centralizerTorusUnits g)⁻¹ := by
  rw [centralizerTorusProjIso_def, mvProjDiagIso_inv]

/-- Every `centralizerTorusProjMap` is a scheme isomorphism. -/
instance instIsIsoCentralizerTorusProjMap (g : Kˣ × Kˣ) : IsIso (centralizerTorusProjMap g) := by
  rw [centralizerTorusProjMap_def]; infer_instance

/-- Scheme-theoretic equivariance of the flat-limit quadric net locus on $\mathbb{P}^4_K$. -/
theorem preimage_flatLimitZeroLocus (g : Kˣ × Kˣ) (c : Fin 3 → K) :
    centralizerTorusProjMap g ⁻¹' flatLimitZeroLocus c =
      flatLimitZeroLocus (centralizerTorusCoeffRep g c) := by
  rw [centralizerTorusProjMap_def, flatLimitZeroLocus_def, flatLimitZeroLocus_def,
    mvProjDiagMap_preimage_zeroLocus, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton]
  ext p; simp only [ProjectiveSpectrum.mem_zeroLocus, Set.insert_subset_iff,
    Set.singleton_subset_iff, SetLike.mem_coe, ← HomogeneousIdeal.mem_iff]
  let u₁ : (MvPolynomial (Fin 5) K)ˣ := Units.map C.toMonoidHom (g.1 * g.2)
  let u₂ : (MvPolynomial (Fin 5) K)ˣ := Units.map C.toMonoidHom (g.1⁻¹ * g.2)
  have hq1 : (u₁ : MvPolynomial (Fin 5) K) *
      mvDiagScaleGradedHom (centralizerTorusUnits g) (flatLimitPolyQ1 c) =
      flatLimitPolyQ1 (centralizerTorusCoeffRep g c) := by
    simpa [u₁] using mvDiagScaleGradedHom_flatLimitPolyQ1 g c
  have hq2 : (u₂ : MvPolynomial (Fin 5) K) *
      mvDiagScaleGradedHom (centralizerTorusUnits g) (flatLimitPolyQ2 c) =
      flatLimitPolyQ2 (centralizerTorusCoeffRep g c) := by
    simpa [u₂] using mvDiagScaleGradedHom_flatLimitPolyQ2 g c
  rw [← hq1, ← hq2, mvDiagScaleGradedHom_flatLimitPolyQ3]
  exact and_congr (Ideal.unit_mul_mem_iff_mem p.asHomogeneousIdeal.toIdeal u₁.isUnit).symm
    (and_congr (Ideal.unit_mul_mem_iff_mem p.asHomogeneousIdeal.toIdeal u₂.isUnit).symm Iff.rfl)

end SchemeFlatLimitLocus

/-! ### Fourth marked point, torus normalizability, and $\overline{M}_{0,4}$ cross-ratio orbits -/

section MarkedPointAndNormalizability

variable {K : Type*} [CommRing K]

/-- Projective coordinates $R(c) = (c_2 c_0, c_1) \in K \times K$ of the fourth marked point. -/
def markedPointR (c : Fin 3 → K) : K × K := (c 2 * c 0, c 1)

/-- Evaluation formula $R(c) = (c_2 c_0, c_1)$ for `AlgebraicGeometry.markedPointR`. -/
@[simp, grind =] theorem markedPointR_apply (c : Fin 3 → K) : markedPointR c = (c 2 * c 0, c 1) :=
  rfl

/-- Homogeneous scaling $R(g \cdot c) = (\alpha \beta^3) \cdot R(c)$ of `markedPointR`. -/
theorem markedPointR_apply_torus (g : Kˣ × Kˣ) (c : Fin 3 → K) :
    markedPointR (centralizerTorusCoeffRep g c) = ((g.1 : K) * (g.2 : K) ^ 3) • markedPointR c := by
  ext
  · simp only [markedPointR_apply, centralizerTorusCoeffRep_apply_two,
      centralizerTorusCoeffRep_apply_zero, Prod.smul_fst, smul_eq_mul]
    linear_combination ((g.1 : K) * (g.2 : K) ^ 3 * c 2 * c 0) * Units.inv_mul g.1
  · simp only [markedPointR_apply, centralizerTorusCoeffRep_apply_one, Prod.smul_snd, smul_eq_mul]

/-- Predicate that some $g \in K^\times \times K^\times$ normalizes $(c_0, c_1)$ to $(1, 1)$. -/
def IsTorusNormalizable (c : Fin 3 → K) : Prop :=
  ∃ g : Kˣ × Kˣ, centralizerTorusCoeffRep g c 0 = 1 ∧ centralizerTorusCoeffRep g c 1 = 1

/-- Definitional equality characterizing `AlgebraicGeometry.IsTorusNormalizable`. -/
theorem isTorusNormalizable_def (c : Fin 3 → K) : IsTorusNormalizable c =
    ∃ g : Kˣ × Kˣ, centralizerTorusCoeffRep g c 0 = 1 ∧ centralizerTorusCoeffRep g c 1 = 1 := rfl

/-- A triple $c \in K^3$ is torus-normalizable iff some $g \in K^\times \times K^\times$ sends
$(c_0, c_1)$ to $(1, 1)$. -/
@[grind =] theorem isTorusNormalizable_iff (c : Fin 3 → K) : IsTorusNormalizable c ↔
    ∃ g : Kˣ × Kˣ, centralizerTorusCoeffRep g c 0 = 1 ∧ centralizerTorusCoeffRep g c 1 = 1 :=
  Iff.rfl

/-- Every torus-normalizable triple $c \in K^3$ has $c_0 \in K^\times$. -/
theorem IsTorusNormalizable.isUnit_zero {c : Fin 3 → K} (hc : IsTorusNormalizable c) :
    IsUnit (c 0) := by
  rcases hc with ⟨g, h0, _⟩; rw [centralizerTorusCoeffRep_apply_zero, mul_comm] at h0
  exact isUnit_iff_exists_inv.mpr ⟨(g.1 : K) ^ 2 * (g.2 : K), h0⟩

/-- Every torus-normalizable triple $c \in K^3$ has $c_1 \in K^\times$. -/
theorem IsTorusNormalizable.isUnit_one {c : Fin 3 → K} (hc : IsTorusNormalizable c) :
    IsUnit (c 1) := by
  rcases hc with ⟨g, _, h1⟩; rw [centralizerTorusCoeffRep_apply_one, mul_comm] at h1
  exact isUnit_iff_exists_inv.mpr ⟨(g.1 : K) * (g.2 : K) ^ 3, h1⟩

end MarkedPointAndNormalizability

section M04CrossRatioAndTorusOrbits

variable {F : Type u} [Field F]

/-- Every torus-normalizable triple $c \in F^3$ over a field $F$ satisfies $c_0 \ne 0$. -/
theorem IsTorusNormalizable.zero_ne_zero {c : Fin 3 → F} (hc : IsTorusNormalizable c) : c 0 ≠ 0 :=
  hc.isUnit_zero.ne_zero

/-- Every torus-normalizable triple $c \in F^3$ over a field $F$ satisfies $c_1 \ne 0$. -/
theorem IsTorusNormalizable.one_ne_zero {c : Fin 3 → F} (hc : IsTorusNormalizable c) : c 1 ≠ 0 :=
  hc.isUnit_one.ne_zero

/-- Affine $\overline{M}_{0,4}$ cross-ratio $\mathrm{cr}(c) = (c_2 c_0) / c_1 \in F$ (non-degenerate
when `IsTorusNormalizable c`, since $c_1 \ne 0$ by `IsTorusNormalizable.one_ne_zero`). -/
def m04CrossRatio (c : Fin 3 → F) : F := (c 2 * c 0) / c 1

/-- Evaluation formula $\mathrm{cr}(c) = (c_2 c_0) / c_1$ for `m04CrossRatio`. -/
theorem m04CrossRatio_def (c : Fin 3 → F) : m04CrossRatio c = (c 2 * c 0) / c 1 := rfl

/-- Invariance of `m04CrossRatio` under $F^\times \times F^\times$. -/
@[simp, grind =] theorem m04CrossRatio_torus (g : Fˣ × Fˣ) (c : Fin 3 → F) :
    m04CrossRatio (centralizerTorusCoeffRep g c) = m04CrossRatio c := by
  have hproj := markedPointR_apply_torus g c
  have hfst : centralizerTorusCoeffRep g c 2 * centralizerTorusCoeffRep g c 0 =
      ((g.1 : F) * (g.2 : F) ^ 3) * (c 2 * c 0) := congrArg Prod.fst hproj
  have hsnd : centralizerTorusCoeffRep g c 1 =
      ((g.1 : F) * (g.2 : F) ^ 3) * c 1 := congrArg Prod.snd hproj
  rw [m04CrossRatio_def, m04CrossRatio_def, hfst, hsnd,
    mul_div_mul_left _ _ (mul_ne_zero g.1.ne_zero (pow_ne_zero 3 g.2.ne_zero))]

/-- Normal form $(1, 1, \mathrm{cr}(c)) \in F^3$ of a flat-limit coefficient triple over $F$. -/
def flatLimitNormalForm (c : Fin 3 → F) : Fin 3 → F := ![1, 1, m04CrossRatio c]

/-- Definitional expansion $(1, 1, \mathrm{cr}(c))$ of `flatLimitNormalForm`. -/
theorem flatLimitNormalForm_def (c : Fin 3 → F) :
    flatLimitNormalForm c = ![1, 1, m04CrossRatio c] := rfl

/-- Zeroth coordinate $1$ of `AlgebraicGeometry.flatLimitNormalForm`. -/
@[simp, grind =] theorem flatLimitNormalForm_zero (c : Fin 3 → F) : flatLimitNormalForm c 0 = 1 :=
  rfl

/-- First coordinate $1$ of `AlgebraicGeometry.flatLimitNormalForm`. -/
@[simp, grind =] theorem flatLimitNormalForm_one (c : Fin 3 → F) : flatLimitNormalForm c 1 = 1 :=
  rfl

/-- Second coordinate $\mathrm{cr}(c)$ of `AlgebraicGeometry.flatLimitNormalForm`. -/
@[simp, grind =] theorem flatLimitNormalForm_two (c : Fin 3 → F) :
    flatLimitNormalForm c 2 = m04CrossRatio c := rfl

/-- Normalizing $(c_0, c_1)$ to $(1, 1)$ sends $c$ to `flatLimitNormalForm c`. -/
theorem torus_eq_flatLimitNormalForm {g : Fˣ × Fˣ} {c : Fin 3 → F}
    (h0 : centralizerTorusCoeffRep g c 0 = 1) (h1 : centralizerTorusCoeffRep g c 1 = 1) :
    centralizerTorusCoeffRep g c = flatLimitNormalForm c := by
  have hcr := m04CrossRatio_torus g c
  rw [m04CrossRatio_def, h0, h1, mul_one, div_one] at hcr
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact hcr

/-- Every torus-normalizable $c \in F^3$ has a torus translate equal to `flatLimitNormalForm c`. -/
theorem IsTorusNormalizable.exists_torus_eq_flatLimitNormalForm {c : Fin 3 → F}
    (hc : IsTorusNormalizable c) :
    ∃ g : Fˣ × Fˣ, centralizerTorusCoeffRep g c = flatLimitNormalForm c := by
  rcases hc with ⟨g, h0, h1⟩; exact ⟨g, torus_eq_flatLimitNormalForm h0 h1⟩

/-- Canonical section $[1 : \mathrm{cr}(c)]$ of `projectiveLine F` on `polynomialChartι F 0`. -/
noncomputable def markedCrossRatioSection (c : Fin 3 → F) :
    Spec (.of F) ⟶ TauCeti.AlgebraicGeometry.projectiveLine F :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (m04CrossRatio c))) ≫
    TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι F 0

/-- Definitional expansion of `AlgebraicGeometry.markedCrossRatioSection c`. -/
theorem markedCrossRatioSection_def (c : Fin 3 → F) : markedCrossRatioSection c =
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (m04CrossRatio c))) ≫
      TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι F 0 := rfl

/-- `markedCrossRatioSection` is a section over `Spec F`. -/
@[reassoc, simp, grind =] theorem markedCrossRatioSection_over (c : Fin 3 → F) :
    markedCrossRatioSection c ≫ (TauCeti.AlgebraicGeometry.projectiveLine F ↘ Spec (.of F)) =
      𝟙 (Spec (.of F)) := by
  rw [markedCrossRatioSection_def, Category.assoc,
    TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι_over, ← Spec.map_comp,
    ← Spec.map_id (.of F)]
  congr 1; ext a; simp

/-- Invariance of `markedCrossRatioSection` under $F^\times \times F^\times$. -/
@[simp, grind =] theorem markedCrossRatioSection_torus (g : Fˣ × Fˣ) (c : Fin 3 → F) :
    markedCrossRatioSection (centralizerTorusCoeffRep g c) = markedCrossRatioSection c := by
  rw [markedCrossRatioSection_def, markedCrossRatioSection_def, m04CrossRatio_torus]

/-- Equality of `markedCrossRatioSection` holds iff `m04CrossRatio` values agree. -/
theorem markedCrossRatioSection_eq_iff (c c' : Fin 3 → F) :
    markedCrossRatioSection c = markedCrossRatioSection c' ↔
      m04CrossRatio c = m04CrossRatio c' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [markedCrossRatioSection_def, markedCrossRatioSection_def, h]⟩
  have hspec := Spec.map_injective
    ((cancel_mono (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι F 0)).mp h)
  simpa using ConcreteCategory.congr_hom hspec Polynomial.X

/-- Torus-normalizable triples in $F^3$ share an orbit iff their `m04CrossRatio` values agree. -/
theorem exists_torus_eq_iff_m04CrossRatio_eq {c c' : Fin 3 → F}
    (hc : IsTorusNormalizable c) (hc' : IsTorusNormalizable c') :
    (∃ g : Fˣ × Fˣ, centralizerTorusCoeffRep g c = c') ↔ m04CrossRatio c = m04CrossRatio c' := by
  let := centralizerTorusCoeffMulAction (K := F)
  refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ (m04CrossRatio_torus g c).symm, fun hcr ↦ ?_⟩
  obtain ⟨g, hg⟩ := hc.exists_torus_eq_flatLimitNormalForm
  obtain ⟨g', hg'⟩ := hc'.exists_torus_eq_flatLimitNormalForm
  have hnf : flatLimitNormalForm c = flatLimitNormalForm c' := by
    rw [flatLimitNormalForm_def, flatLimitNormalForm_def, hcr]
  refine ⟨g'⁻¹ * g, ?_⟩; change (g'⁻¹ * g) • c = c'
  have hg_smul : g • c = flatLimitNormalForm c := hg
  have hg'_smul : g' • c' = flatLimitNormalForm c' := hg'
  rw [mul_smul, hg_smul, hnf, ← hg'_smul, inv_smul_smul]

/-- Torus-normalizable triples in $F^3$ share an orbit iff their $\mathbb{P}^1_F$ sections agree. -/
theorem exists_torus_eq_iff_markedCrossRatioSection_eq {c c' : Fin 3 → F}
    (hc : IsTorusNormalizable c) (hc' : IsTorusNormalizable c') :
    (∃ g : Fˣ × Fˣ, centralizerTorusCoeffRep g c = c') ↔
      markedCrossRatioSection c = markedCrossRatioSection c' :=
  (exists_torus_eq_iff_m04CrossRatio_eq hc hc').trans (markedCrossRatioSection_eq_iff c c').symm

/-- `MulAction.orbit` formulation under `centralizerTorusCoeffMulAction`: two torus-normalizable
triples $c, c' \in F^3$ have the same orbit iff their $\overline{M}_{0,4}$ cross-ratios agree. -/
theorem orbit_eq_orbit_iff_m04CrossRatio_eq {c c' : Fin 3 → F}
    (hc : IsTorusNormalizable c) (hc' : IsTorusNormalizable c') :
    let := centralizerTorusCoeffMulAction (K := F)
    MulAction.orbit (Fˣ × Fˣ) c = MulAction.orbit (Fˣ × Fˣ) c' ↔
      m04CrossRatio c = m04CrossRatio c' := by
  let := centralizerTorusCoeffMulAction (K := F)
  dsimp only; rw [MulAction.orbit_eq_iff, MulAction.mem_orbit_iff]
  exact (exists_torus_eq_iff_m04CrossRatio_eq hc' hc).trans eq_comm

/-- `MulAction.orbit` formulation under `centralizerTorusCoeffMulAction`: two torus-normalizable
triples $c, c' \in F^3$ have the same orbit iff their $\mathbb{P}^1_F$ sections agree. -/
theorem orbit_eq_orbit_iff_markedCrossRatioSection_eq {c c' : Fin 3 → F}
    (hc : IsTorusNormalizable c) (hc' : IsTorusNormalizable c') :
    let := centralizerTorusCoeffMulAction (K := F)
    MulAction.orbit (Fˣ × Fˣ) c = MulAction.orbit (Fˣ × Fˣ) c' ↔
      markedCrossRatioSection c = markedCrossRatioSection c' :=
  (orbit_eq_orbit_iff_m04CrossRatio_eq hc hc').trans (markedCrossRatioSection_eq_iff c c').symm

end M04CrossRatioAndTorusOrbits

section NormalizabilityWitnesses

/-- Positive witness: $(4, 2, 6) \in \mathbb{Q}^3$ is torus-normalizable via $(1/2, 1)$. -/
theorem isTorusNormalizable_four_two_six : IsTorusNormalizable (![(4 : ℚ), 2, 6]) := by
  refine ⟨(Units.mk0 (1 / 2 : ℚ) (by norm_num), 1), ?_, ?_⟩
  · simp only [centralizerTorusCoeffRep_apply_zero, Units.val_mk0, Units.val_one]; norm_num
  · simp only [centralizerTorusCoeffRep_apply_one, Units.val_mk0, Units.val_one]; norm_num

/-- Negative witness: $(0, 1, 1) \in \mathbb{Q}^3$ is not torus-normalizable. -/
theorem not_isTorusNormalizable_zero_one_one : ¬ IsTorusNormalizable (![(0 : ℚ), 1, 1]) :=
  fun hc ↦ hc.zero_ne_zero rfl

/-- Negative witness: $(1, 0, 1) \in \mathbb{Q}^3$ is not torus-normalizable. -/
theorem not_isTorusNormalizable_one_zero_one : ¬ IsTorusNormalizable (![(1 : ℚ), 0, 1]) :=
  fun hc ↦ hc.one_ne_zero rfl

end NormalizabilityWitnesses

end AlgebraicGeometry
