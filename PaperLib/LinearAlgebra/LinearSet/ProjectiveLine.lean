module

public import PaperLib.FieldTheory.FiniteDirection.CarlitzMcConnel
public import PaperLib.FieldTheory.FiniteDirection.Defs
public import PaperLib.FieldTheory.FiniteDirection.Linearized
public import PaperLib.FieldTheory.FiniteDirection.Redei
public import PaperLib.FieldTheory.FiniteDirection.Theorem
public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.LinearSet.MinimumSize
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Linear Sets on the Projective Line: Maximum Field of Linearity and Rank Uniqueness

This module develops the structure theory of rank-$n$ $F$-linear sets on the projective line
$\mathbb{P}_E(V)$ ($\dim_E V = 2$, $n = [E : F]$) over finite fields $E / F$, bridging the
Ball–Blokhuis–Brouwer–Storme–Szőnyi (1999) / Ball (2003) Direction Theorem
(`PaperLib.FieldTheory.FiniteDirection`) with the De Beule–Van de Voorde (2019) Minimum Size
Theorem (`PaperLib.LinearAlgebra.LinearSet.MinimumSize`):

1. **Subfield weight scaling and maximum-field uniqueness**:
   uniqueness `IsMaxFieldOfLinearity.unique`, promotion invariance
   `linearSet_toSubmoduleOfIsLinearOver`, `finrank_mul_finrank_toSubmoduleOfIsLinearOver`,
   `finrank_mul_linearSetWeight_toSubmoduleOfIsLinearOver`, the $K$-linear minimum-size lower bound
   `pow_sub_add_one_le_ncard_linearSet_of_isLinearOver`, and the projective-line maximality
   criterion `isMaxFieldOfLinearity_of_isLinearOver_of_exists_weight_eq`.
2. **Csajbók–Marino–Polverino Theorem** (CsMP 2018):
   both in graph coordinates (`isLinearOver_graph_of_minWeight`) and coordinate-free on any
   $2$-dimensional $E$-space (`isLinearOver_and_isMaxFieldOfLinearity_of_finrank_eq_two`),
   together with existence of the maximal minimum weight (`exists_max_minWeight_of_ne_bot`),
   the full equivalence `isMaxFieldOfLinearity_iff_minWeight_eq_finrank`, the base-field
   specialization `isMaxFieldOfLinearity_bot_iff_exists_weight_one`, and automatic $K$-linearity
   of rank-$n$ defining subspaces `isLinearOver_of_isMaxFieldOfLinearity_of_finrank_eq_two`.
3. **Rank uniqueness on the projective line** (CsMP 2018, Proposition 2.3):
   rank uniqueness under a weight-$1$ point (`finrank_eq_of_linearSet_eq_of_exists_weight_one`),
   under base maximum field of linearity
   (`finrank_eq_of_linearSet_eq_of_isMaxFieldOfLinearity_bot`),
   and relative to any maximum field of linearity $K$ for $K$-linear defining subspaces
   (`finrank_eq_of_linearSet_eq_of_isLinearOver_maxField`); conversely, the general hyperplane
   rank-drop construction (`exists_finrank_lt_linearSet_eq_of_two_le_weight`) yields the exact
   equivalence `isMaxFieldOfLinearity_bot_iff_forall_finrank_eq` characterizing rank uniqueness
   on $\mathbb{P}_E(V)$ as $K_{\max}(L_U) = \bot$.
4. **Concrete witnesses and sharpness counterexamples**:
   witnesses on `GaloisField 2 2` over `ZMod 2` ($d = 1$ with unique rank and $d = 2$ with
   non-unique rank $1 \ne 2$), and a non-singleton witness on `GaloisField 2 4` over `ZMod 2`
   ($d = 2 \mid 4$, $|L_U| \ge 5 > 1$, with non-unique rank $3 \ne 4$).
5. **Weight-$\ge 2$ subfield-span extension conjecture, proved special cases, and conditional
   corollaries**:
   the object-wise predicate `HasSubfieldSpanExtension E U w` and the open conjecture
   `SubfieldSpanExtensionConjectureFor F E V`, linear-equivalence invariance, unconditional proofs
   when $\dim_E \langle U \rangle_E \le 1$, on $\mathbb{P}^1$, for $\dim_E V \le 1$, and for
   $\dim_F U \le 3$, sharpness at $U = \bot$ vs. $U \ne \bot$ on `GaloisField 2 2`, and
   conditional weight-$1$ existence, minimum-size bounds under `IsMaxFieldOfLinearity F E L_U ⊥`,
   and prime-degree projective-subspace rigidity.

## Main declarations

* `Projectivization.IsMaxFieldOfLinearity.unique`
* `Projectivization.pow_sub_add_one_le_ncard_linearSet_of_isLinearOver`
* `Projectivization.isMaxFieldOfLinearity_of_isLinearOver_of_exists_weight_eq`
* `Projectivization.isLinearOver_graph_of_minWeight`
* `Projectivization.isLinearOver_and_isMaxFieldOfLinearity_of_finrank_eq_two`
* `Projectivization.isMaxFieldOfLinearity_iff_minWeight_eq_finrank`
* `Projectivization.isMaxFieldOfLinearity_bot_iff_exists_weight_one`
* `Projectivization.isLinearOver_of_isMaxFieldOfLinearity_of_finrank_eq_two`
* `Projectivization.finrank_eq_of_linearSet_eq_of_exists_weight_one`
* `Projectivization.finrank_eq_of_linearSet_eq_of_isMaxFieldOfLinearity_bot`
* `Projectivization.finrank_eq_of_linearSet_eq_of_isLinearOver_maxField`
* `Projectivization.exists_finrank_lt_linearSet_eq_of_two_le_weight`
* `Projectivization.isMaxFieldOfLinearity_bot_iff_forall_finrank_eq`
* `Projectivization.HasSubfieldSpanExtension`
* `Projectivization.SubfieldSpanExtensionConjectureFor`
* `Projectivization.subfieldSpanExtensionConjectureFor_congr`
* `Projectivization.hasSubfieldSpanExtension_of_finrank_span_le_one`
* `Projectivization.hasSubfieldSpanExtension_of_finrank_eq_two`
* `Projectivization.subfieldSpanExtensionConjectureFor_of_finrank_le_one`
* `Projectivization.hasSubfieldSpanExtension_of_finrank_le_three`
* `Projectivization.exists_weight_one_of_isMaxFieldOfLinearity_bot`
* `Projectivization.pow_add_one_le_ncard_linearSet_of_isMaxFieldOfLinearity_bot`
* `Projectivization.pow_add_qSum_le_ncard_linearSet_of_isMaxFieldOfLinearity_bot`
* `Projectivization.exists_subspace_eq_linearSet_of_prime_finrank`
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### 1. Subfield Weight Scaling and Maximum-Field Maximality -/

section SubfieldScaling

variable {F E V W : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [AddCommGroup W] [Module F W] [Module E W] [IsScalarTower F E W]

/-- Over a finite field $E / F$, the maximum field of linearity of a projective subset $L$ is
unique. -/
theorem IsMaxFieldOfLinearity.unique [Finite E] {L : Set (ℙ E V)} {K₁ K₂ : IntermediateField F E}
    (h₁ : IsMaxFieldOfLinearity F E L K₁) (h₂ : IsMaxFieldOfLinearity F E L K₂) :
    K₁ = K₂ :=
  (IntermediateField.eq_iff_finrank_eq K₁ K₂).mpr (le_antisymm (h₂.2 K₁ h₁.1) (h₁.2 K₂ h₂.1))

omit [IsScalarTower F E V] in
/-- Promoting a $K$-linear $F$-submodule $U \le V$ to a $K$-submodule preserves its linear set in
$\mathbb{P}_E(V)$. -/
@[simp]
theorem linearSet_toSubmoduleOfIsLinearOver {K : IntermediateField F E} {U : Submodule F V}
    (hU : IsLinearOver K U) :
    linearSet E (toSubmoduleOfIsLinearOver hU) = linearSet E U := rfl

/-- Equivariance of `IsLinearOver` under an $E$-linear isomorphism `e : V ≃ₗ[E] W`. -/
theorem isLinearOver_map_linearEquiv_iff (e : V ≃ₗ[E] W)
    {K : IntermediateField F E} {U : Submodule F V} :
    IsLinearOver K (U.map (e.restrictScalars F).toLinearMap) ↔ IsLinearOver K U := by
  rw [isLinearOver_iff, isLinearOver_iff]
  refine ⟨fun h c hc u hu ↦ ?_, fun h c hc w hw ↦ ?_⟩
  · have hmem : c • e u ∈ U.map (e.restrictScalars F).toLinearMap :=
      h c hc (e u) (Submodule.mem_map_of_mem hu)
    obtain ⟨u', hu', hu'eq⟩ := Submodule.mem_map.mp hmem
    have hcu : u' = c • u := e.injective (hu'eq.trans (e.map_smul c u).symm)
    exact hcu ▸ hu'
  · obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hw
    change c • e u ∈ U.map (e.restrictScalars F).toLinearMap
    rw [← e.map_smul c u]
    exact Submodule.mem_map_of_mem (h c hc u hu)

/-- Dimension scaling for promotion of a $K$-linear $F$-submodule:
$[K : F] \cdot \dim_K U_K = \dim_F U$. -/
theorem finrank_mul_finrank_toSubmoduleOfIsLinearOver
    {K : IntermediateField F E} {U : Submodule F V} (hU : IsLinearOver K U)
    [Module.Finite F U] :
    Module.finrank F K * Module.finrank K (toSubmoduleOfIsLinearOver hU) = Module.finrank F U := by
  let W : Submodule K V := toSubmoduleOfIsLinearOver hU
  let _ : Module F W := inferInstanceAs (Module F ↥(W.restrictScalars F))
  have _ : IsScalarTower F K W := ⟨fun a c w ↦ Subtype.ext (smul_assoc a c (w : V))⟩
  have _ : Module.Finite F W := inferInstanceAs (Module.Finite F U)
  have _ : Module.Finite K W := Module.Finite.of_restrictScalars_finite F K W
  exact Module.finrank_mul_finrank F K W

/-- Point-weight scaling under promotion of a $K$-linear $F$-submodule:
$[K : F] \cdot w_{U_K}(P) = w_U(P)$ for every point $P \in \mathbb{P}_E(V)$. -/
theorem finrank_mul_linearSetWeight_toSubmoduleOfIsLinearOver
    {K : IntermediateField F E} {U : Submodule F V} (hU : IsLinearOver K U)
    [Module.Finite F U] (P : ℙ E V) :
    Module.finrank F K * linearSetWeight E (toSubmoduleOfIsLinearOver hU) P =
      linearSetWeight E U P := by
  let _ : IsScalarTower K E V := ⟨fun c e v ↦ smul_assoc (c : E) e v⟩
  have hinf : Module.Finite F ↥((P.submodule.restrictScalars F) ⊓ U) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right)
      (Submodule.inclusion_injective inf_le_right)
  have hlin_inf : IsLinearOver K ((P.submodule.restrictScalars F) ⊓ U) :=
    isLinearOver_inf_submodule hU P
  have heq : toSubmoduleOfIsLinearOver hlin_inf =
      (P.submodule.restrictScalars K) ⊓ toSubmoduleOfIsLinearOver hU := rfl
  rw [linearSetWeight_def, linearSetWeight_def, ← heq]
  exact finrank_mul_finrank_toSubmoduleOfIsLinearOver hlin_inf

/-- **De Beule–Van de Voorde lower bound for $K$-linear sets**: if $U \le V$ is $K$-linear with
$2 [K : F] \le \dim_F U$ and admits a point $P \in L_U$ of minimal weight $w_U(P) = [K : F]$,
then $|F|^{\dim_F U - [K : F]} + 1 \le |L_U|$. -/
theorem pow_sub_add_one_le_ncard_linearSet_of_isLinearOver [Finite E] [FiniteDimensional E V]
    {K : IntermediateField F E} {U : Submodule F V} (hU : IsLinearOver K U)
    (h2d : 2 * Module.finrank F K ≤ Module.finrank F U)
    (hP : ∃ P ∈ linearSet E U, linearSetWeight E U P = Module.finrank F K) :
    Nat.card F ^ (Module.finrank F U - Module.finrank F K) + 1 ≤ (linearSet E U).ncard := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  have _ : IsScalarTower K E V := ⟨fun c e v ↦ smul_assoc (c : E) e v⟩
  let UK : Submodule K V := toSubmoduleOfIsLinearOver hU
  have hd_pos : 0 < Module.finrank F K := Module.finrank_pos
  have hdim_mul : Module.finrank F K * Module.finrank K UK = Module.finrank F U :=
    finrank_mul_finrank_toSubmoduleOfIsLinearOver hU
  have hk2 : 2 ≤ Module.finrank K UK := by nlinarith
  obtain ⟨P, hPU, hwP⟩ := hP
  have hwPK : linearSetWeight E UK P = 1 := by
    have hmul := finrank_mul_linearSetWeight_toSubmoduleOfIsLinearOver hU P
    rw [hwP] at hmul
    exact Nat.eq_of_mul_eq_mul_left hd_pos (hmul.trans (mul_one _).symm)
  have hbound := pow_add_one_le_ncard_linearSet_of_weight_one (F := K) (E := E) (U := UK)
    hk2 ⟨P, hPU, hwPK⟩
  rw [linearSet_toSubmoduleOfIsLinearOver hU, Module.natCard_eq_pow_finrank (K := F) (V := K),
    ← pow_mul, Nat.mul_sub_left_distrib, mul_one, hdim_mul] at hbound
  exact hbound

/-- Pure arithmetic contradiction used to prove maximality of the field of linearity on a
projective line: for $q \ge 2$ and $1 \le d < k'$, $d < n$, the inequality
$(q^{k'} - 1)(q^{n - d} + 1) \le q^n - 1$ is impossible. -/
private lemma not_mul_pow_sub_add_one_le {q n d k' : ℕ}
    (hq : 2 ≤ q) (hd1 : 1 ≤ d) (hdn : d < n) (hdk : d < k')
    (hle : (q ^ k' - 1) * (q ^ (n - d) + 1) ≤ q ^ n - 1) : False := by
  have hqk : 1 ≤ q ^ k' := Nat.one_le_pow k' q (by omega)
  have hqn : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
  have hmul_add : (q ^ k' - 1) * (q ^ (n - d) + 1) + (q ^ (n - d) + 1) =
      q ^ (k' + (n - d)) + q ^ k' := by
    calc (q ^ k' - 1) * (q ^ (n - d) + 1) + (q ^ (n - d) + 1)
        = q ^ k' * (q ^ (n - d) + 1) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hqk]
      _ = q ^ k' * q ^ (n - d) + q ^ k' := by rw [mul_add, mul_one]
      _ = q ^ (k' + (n - d)) + q ^ k' := by rw [pow_add]
  have hpow_ge : 2 * q ^ n ≤ q ^ (k' + (n - d)) := by
    calc 2 * q ^ n ≤ q * q ^ n := Nat.mul_le_mul_right _ hq
      _ = q ^ (n + 1) := by rw [pow_succ']
      _ ≤ q ^ (k' + (n - d)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_le : q ^ (n - d) ≤ q ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **Projective-line maximality criterion**: in $\mathbb{P}_E(V)$ with $\dim_E V = 2$ over finite
fields $E / F$, if an $F$-submodule $U \le V$ has $\dim_F U = [E : F]$, is $K$-linear for an
intermediate field $K$ of $E / F$, and admits a point $P \in L_U$ of weight $[K : F]$, then $K$ is
the maximum field of linearity of `linearSet E U`. -/
theorem isMaxFieldOfLinearity_of_isLinearOver_of_exists_weight_eq [Finite E]
    [FiniteDimensional E V] (hV : Module.finrank E V = 2) {U : Submodule F V}
    (hU : Module.finrank F U = Module.finrank F E) {K : IntermediateField F E}
    (hUK : IsLinearOver K U)
    (hP : ∃ P ∈ linearSet E U, linearSetWeight E U P = Module.finrank F K) :
    IsMaxFieldOfLinearity F E (linearSet E U) K := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  have _ : Finite V := Module.finite_of_finite E
  refine ⟨isIntermediateFieldLinearSet_iff_exists_isLinearOver.mpr ⟨U, hUK, rfl⟩,
    fun K' hK' ↦ ?_⟩
  set d := Module.finrank F K
  set k' := Module.finrank F K'
  set n := Module.finrank F E
  have hd_dvd_n : d ∣ n := Module.finrank_dvd_finrank_right F K E
  have hk'_dvd_n : k' ∣ n := Module.finrank_dvd_finrank_right F K' E
  have hn_pos : 0 < n := Module.finrank_pos
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_le_n : d ≤ n := Nat.le_of_dvd hn_pos hd_dvd_n
  have hk'_le_n : k' ≤ n := Nat.le_of_dvd hn_pos hk'_dvd_n
  by_cases hdn : d = n
  · omega
  · have hd_lt_n : d < n := lt_of_le_of_ne hd_le_n hdn
    have h2d_le_n : 2 * d ≤ n := by
      rcases hd_dvd_n with ⟨m, hm⟩
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm_cases : m = 0 ∨ m = 1 := by omega
        rcases hm_cases with rfl | rfl <;> simp at hm <;> omega
      nlinarith
    have hlower : Nat.card F ^ (n - d) + 1 ≤ (linearSet E U).ncard := by
      simpa [hU] using pow_sub_add_one_le_ncard_linearSet_of_isLinearOver hUK (hU ▸ h2d_le_n) hP
    obtain ⟨W, hW_eq⟩ := hK'
    have _ : IsScalarTower K' E V := ⟨fun c e v ↦ smul_assoc (c : E) e v⟩
    have hU_ne_univ : linearSet E U ≠ Set.univ :=
      (linearSet_ne_univ_iff_finrank_le (by omega) U).mpr (by rw [hV, hU]; omega)
    have hW_dim_le : Module.finrank F (W.restrictScalars F) ≤ n := by
      have hne : linearSet E (W.restrictScalars F) ≠ Set.univ := hW_eq.symm ▸ hU_ne_univ
      have hle := (linearSet_ne_univ_iff_finrank_le (by omega) (W.restrictScalars F)).mp hne
      rw [hV] at hle; omega
    have hW_mul : k' * Module.finrank K' W = Module.finrank F (W.restrictScalars F) := by
      let _ : Module F W := inferInstanceAs (Module F ↥(W.restrictScalars F))
      have _ : IsScalarTower F K' W := ⟨fun a c w ↦ Subtype.ext (smul_assoc a c (w : V))⟩
      have _ : Module.Finite F W := Module.Finite.of_finite
      have _ : Module.Finite K' W := Module.Finite.of_finite
      exact Module.finrank_mul_finrank F K' W
    have hupper_K' := mul_ncard_linearSet_le (F := K') (E := E) W
    have hlin_W : linearSet E W = linearSet E U := hW_eq
    rw [hlin_W, Module.natCard_eq_pow_finrank (K := F) (V := K'), ← pow_mul, hW_mul] at hupper_K'
    have hupper : (Nat.card F ^ k' - 1) * (linearSet E U).ncard ≤ Nat.card F ^ n - 1 :=
      hupper_K'.trans (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (Nat.one_le_of_lt Finite.one_lt_card) hW_dim_le) 1)
    by_contra hlt
    have hdk : d < k' := by omega
    have hcomb : (Nat.card F ^ k' - 1) * (Nat.card F ^ (n - d) + 1) ≤ Nat.card F ^ n - 1 :=
      (Nat.mul_le_mul_left _ hlower).trans hupper
    exact not_mul_pow_sub_add_one_le Finite.one_lt_card hd_pos hd_lt_n hdk hcomb

end SubfieldScaling

/-! ### 2. Csajbók–Marino–Polverino Theorem on the Projective Line -/

section CsMP

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

private lemma mem_directionSet_iff_mk_one_mem_linearSet_graph (f : E →ₗ[F] E) (a : E) :
    a ∈ FiniteField.directionSet f ↔
      mk E ((1 : E), a) (by simp) ∈ linearSet E (LinearMap.graph f) := by
  rw [FiniteField.mem_directionSet, mk_one_mem_linearSet_graph_iff]
  refine ⟨fun ⟨x, y, hxy, hdiv⟩ ↦ ⟨x - y, sub_ne_zero.mpr hxy, by rwa [map_sub]⟩,
    fun ⟨x, hx0, hdiv⟩ ↦ ⟨x, 0, hx0, by simpa using hdiv⟩⟩

private lemma linearSetWeight_graph_mk_one_eq_ker_mulLeft (f : E →ₗ[F] E) (a : E) :
    linearSetWeight E (LinearMap.graph f) (mk E ((1 : E), a) (by simp)) =
      Module.finrank F (LinearMap.ker (f - LinearMap.mulLeft F a)) := by
  rw [linearSetWeight_graph_mk_one]
  congr 2

private lemma exists_mk_one_eq_of_mem_linearSet_graph {f : E →ₗ[F] E} {P : ℙ E (E × E)}
    (hP : P ∈ linearSet E (LinearMap.graph f)) :
    ∃ a : E, mk E ((1 : E), a) (by simp) = P := by
  have hne : P ≠ mk E ((0 : E), (1 : E)) (by simp) :=
    fun h ↦ mk_zero_one_notMem_linearSet_graph f (h ▸ hP)
  induction P using ind with | h v hv =>
  rcases v with ⟨x, y⟩
  have hx0 : x ≠ 0 := fun hx ↦ by
    subst hx
    exact hne ((mk_eq_mk_iff' E _ _ hv (by simp)).mpr ⟨y, by simp⟩)
  exact ⟨x⁻¹ * y, (mk_eq_mk_iff' E _ _ (by simp) hv).mpr
    ⟨x⁻¹, Prod.ext (by simp [inv_mul_cancel₀ hx0]) (by simp)⟩⟩

/-- **Csajbók–Marino–Polverino Theorem (function-graph form)**: let $E / F$ be a finite extension
of finite fields and let $f : E \to_F E$ be an $F$-linear endomorphism. If $d \ge 1$ is maximal
such that every point of `linearSet E (LinearMap.graph f)` has weight at least $d$, then
$d \mid [E : F]$, `LinearMap.graph f` is linear over `IntermediateField.frobeniusPow F E d`, and
`IntermediateField.frobeniusPow F E d` is the maximum field of linearity of
`linearSet E (LinearMap.graph f)`. -/
theorem isLinearOver_graph_of_minWeight [Finite F] [Finite E]
    (f : E →ₗ[F] E) {d : ℕ} (hd1 : 1 ≤ d)
    (hmin : ∀ P ∈ linearSet E (LinearMap.graph f),
      d ≤ linearSetWeight E (LinearMap.graph f) P)
    (hmax : ∀ d' : ℕ,
      (∀ P ∈ linearSet E (LinearMap.graph f),
        d' ≤ linearSetWeight E (LinearMap.graph f) P) → d' ≤ d) :
    d ∣ Module.finrank F E ∧
      IsLinearOver (IntermediateField.frobeniusPow F E d) (LinearMap.graph f) ∧
      IsMaxFieldOfLinearity F E (linearSet E (LinearMap.graph f))
        (IntermediateField.frobeniusPow F E d) := by
  have hmin_dir : ∀ a ∈ FiniteField.directionSet f,
      d ≤ Module.finrank F (LinearMap.ker (f - LinearMap.mulLeft F a)) := fun a ha ↦ by
    rw [← linearSetWeight_graph_mk_one_eq_ker_mulLeft]
    exact hmin _ ((mem_directionSet_iff_mk_one_mem_linearSet_graph f a).mp ha)
  have hmax_dir : ∀ d' : ℕ,
      (∀ a ∈ FiniteField.directionSet f,
        d' ≤ Module.finrank F (LinearMap.ker (f - LinearMap.mulLeft F a))) → d' ≤ d := by
    intro d' hd'
    refine hmax d' fun P hP ↦ ?_
    obtain ⟨a, rfl⟩ := exists_mk_one_eq_of_mem_linearSet_graph hP
    rw [linearSetWeight_graph_mk_one_eq_ker_mulLeft]
    exact hd' a ((mem_directionSet_iff_mk_one_mem_linearSet_graph f a).mpr hP)
  obtain ⟨hdvd, hf_lin⟩ := FiniteField.isLinearOver_of_linearMap_minWeight f hd1 hmin_dir hmax_dir
  have hlin : IsLinearOver (IntermediateField.frobeniusPow F E d) (LinearMap.graph f) :=
    (isLinearOver_graph_iff _ f).mpr hf_lin
  have hex_wt : ∃ P ∈ linearSet E (LinearMap.graph f),
      linearSetWeight E (LinearMap.graph f) P = d := by
    by_contra hall
    push Not at hall
    have hsucc : ∀ P ∈ linearSet E (LinearMap.graph f),
        d + 1 ≤ linearSetWeight E (LinearMap.graph f) P := fun P hP ↦ by
      have h1 := hmin P hP
      have h2 := hall P hP
      omega
    have := hmax (d + 1) hsucc
    omega
  have hV2 : Module.finrank E (E × E) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hmaxField : IsMaxFieldOfLinearity F E (linearSet E (LinearMap.graph f))
      (IntermediateField.frobeniusPow F E d) :=
    isMaxFieldOfLinearity_of_isLinearOver_of_exists_weight_eq hV2 (finrank_linearMap_graph f) hlin
      (by rwa [IntermediateField.finrank_frobeniusPow_of_dvd hdvd])
  exact ⟨hdvd, hlin, hmaxField⟩

/-- **Csajbók–Marino–Polverino Theorem (coordinate-free projective-line form)**: over finite fields
$E / F$, let $V$ be a $2$-dimensional $E$-vector space and $U \le V$ an $F$-subspace of dimension
$[E : F]$. If $d \ge 1$ is maximal such that every point of `linearSet E U` has weight at least
$d$, then $d \mid [E : F]$, $U$ is linear over `IntermediateField.frobeniusPow F E d`, and
`IntermediateField.frobeniusPow F E d` is the maximum field of linearity of `linearSet E U`. -/
theorem isLinearOver_and_isMaxFieldOfLinearity_of_finrank_eq_two [Finite F] [Finite E]
    [FiniteDimensional E V] (hV : Module.finrank E V = 2)
    {U : Submodule F V} (hU : Module.finrank F U = Module.finrank F E)
    {d : ℕ} (hd1 : 1 ≤ d)
    (hmin : ∀ P ∈ linearSet E U, d ≤ linearSetWeight E U P)
    (hmax : ∀ d' : ℕ, (∀ P ∈ linearSet E U, d' ≤ linearSetWeight E U P) → d' ≤ d) :
    d ∣ Module.finrank F E ∧
      IsLinearOver (IntermediateField.frobeniusPow F E d) U ∧
      IsMaxFieldOfLinearity F E (linearSet E U) (IntermediateField.frobeniusPow F E d) := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  have hne_univ : linearSet E U ≠ Set.univ :=
    (linearSet_ne_univ_iff_finrank_le (by omega) U).mpr (by rw [hV, hU]; omega)
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : ℙ E V, P₀ ∉ linearSet E U := by
    by_contra hall; push Not at hall; exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
  have hU_ne_bot : U ≠ ⊥ := fun hbot ↦ by
    have h0 : Module.finrank F U = 0 := hbot ▸ finrank_bot F V
    have hpos : 0 < Module.finrank F E := Module.finrank_pos
    omega
  obtain ⟨P₁, hP₁⟩ : (linearSet E U).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (mt (linearSet_eq_empty_iff (E := E)).mp hU_ne_bot)
  have hne : P₁ ≠ P₀ := fun h ↦ hP₀ (h ▸ hP₁)
  obtain ⟨e, f, _, _, hgraph⟩ := exists_linearEquiv_eq_graph_of_notMem hV hU hP₀ hne
  have hmin_f : ∀ Q ∈ linearSet E (LinearMap.graph f),
      d ≤ linearSetWeight E (LinearMap.graph f) Q := by
    intro Q hQ
    rw [← hgraph, ← linearSet_map_linearEquiv] at hQ
    obtain ⟨P, hPU, rfl⟩ := hQ
    rw [← hgraph, linearSetWeight_map_linearEquiv]
    exact hmin P hPU
  have hmax_f : ∀ d' : ℕ,
      (∀ Q ∈ linearSet E (LinearMap.graph f),
        d' ≤ linearSetWeight E (LinearMap.graph f) Q) → d' ≤ d := by
    intro d' hd'
    refine hmax d' fun P hP ↦ ?_
    have hmem : mapEquiv e P ∈ linearSet E (LinearMap.graph f) := by
      rw [← hgraph, ← linearSet_map_linearEquiv]
      exact Set.mem_image_of_mem _ hP
    have hle := hd' (mapEquiv e P) hmem
    rwa [← hgraph, linearSetWeight_map_linearEquiv] at hle
  obtain ⟨hdvd, hlin_f, hmax_f⟩ := isLinearOver_graph_of_minWeight f hd1 hmin_f hmax_f
  have hlin_U : IsLinearOver (IntermediateField.frobeniusPow F E d) U :=
    (isLinearOver_map_linearEquiv_iff e).mp (hgraph.symm ▸ hlin_f)
  have hmax_U : IsMaxFieldOfLinearity F E (linearSet E U)
      (IntermediateField.frobeniusPow F E d) := by
    rw [← isMaxFieldOfLinearity_mapEquiv_iff e, linearSet_map_linearEquiv, hgraph]
    exact hmax_f
  exact ⟨hdvd, hlin_U, hmax_U⟩

/-- Existence of the maximal minimum point weight for any nonzero finite-dimensional $F$-submodule
$U \le V$. -/
theorem exists_max_minWeight_of_ne_bot {U : Submodule F V} [Module.Finite F U] (hU : U ≠ ⊥) :
    ∃ d : ℕ, 1 ≤ d ∧
      (∀ P ∈ linearSet E U, d ≤ linearSetWeight E U P) ∧
      (∀ d' : ℕ, (∀ P ∈ linearSet E U, d' ≤ linearSetWeight E U P) → d' ≤ d) ∧
      ∃ P ∈ linearSet E U, linearSetWeight E U P = d := by
  classical
  have hne : (linearSet E U).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (mt (linearSet_eq_empty_iff (E := E)).mp hU)
  let S : Set ℕ := {w | ∃ P ∈ linearSet E U, linearSetWeight E U P = w}
  have hSne : S.Nonempty := by
    obtain ⟨P, hP⟩ := hne
    exact ⟨linearSetWeight E U P, P, hP, rfl⟩
  let d := Nat.find hSne
  obtain ⟨P₀, hP₀U, hwP₀⟩ := Nat.find_spec hSne
  have hmin : ∀ P ∈ linearSet E U, d ≤ linearSetWeight E U P := fun P hP ↦
    Nat.find_min' hSne ⟨P, hP, rfl⟩
  have hd1 : 1 ≤ d := by
    have hpos := (linearSetWeight_pos_iff_mem_linearSet U P₀).mpr hP₀U
    omega
  refine ⟨d, hd1, hmin, fun d' hd' ↦ ?_, P₀, hP₀U, hwP₀⟩
  simpa [hwP₀] using hd' P₀ hP₀U

omit [Module E V] [IsScalarTower F E V] in
private lemma submodule_ne_bot_of_finrank_eq_field [FiniteDimensional F E] {U : Submodule F V}
    (hU : Module.finrank F U = Module.finrank F E) : U ≠ ⊥ := fun hbot ↦ by
  have h0 : Module.finrank F U = 0 := hbot ▸ finrank_bot F V
  exact Module.finrank_pos.ne' (hU.symm.trans h0)

/-- Complete characterization of the maximum field of linearity of a rank-$n$ linear set on the
projective line $\mathbb{P}_E(V)$: $K$ is the maximum field of linearity of `linearSet E U` if and
only if $[K : F]$ is the exact minimum point weight of `linearSet E U`. -/
theorem isMaxFieldOfLinearity_iff_minWeight_eq_finrank [Finite E] [FiniteDimensional E V]
    (hV : Module.finrank E V = 2) {U : Submodule F V}
    (hU : Module.finrank F U = Module.finrank F E) (K : IntermediateField F E) :
    IsMaxFieldOfLinearity F E (linearSet E U) K ↔
      (∀ P ∈ linearSet E U, Module.finrank F K ≤ linearSetWeight E U P) ∧
      ∃ P ∈ linearSet E U, linearSetWeight E U P = Module.finrank F K := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  obtain ⟨d, hd1, hmin_d, hmax_d, P₀, hP₀U, hwP₀⟩ :=
    exists_max_minWeight_of_ne_bot (E := E) (submodule_ne_bot_of_finrank_eq_field hU)
  obtain ⟨hdvd, _, hmaxField_d⟩ :=
    isLinearOver_and_isMaxFieldOfLinearity_of_finrank_eq_two hV hU hd1 hmin_d hmax_d
  have hdeg_d : Module.finrank F (IntermediateField.frobeniusPow F E d) = d :=
    IntermediateField.finrank_frobeniusPow_of_dvd hdvd
  refine ⟨fun hK ↦ ?_, fun ⟨hminK, P₁, hP₁U, hwP₁⟩ ↦ ?_⟩
  · have hKeq : K = IntermediateField.frobeniusPow F E d := hK.unique hmaxField_d
    rw [hKeq, hdeg_d]
    exact ⟨hmin_d, P₀, hP₀U, hwP₀⟩
  · have hd_eq : Module.finrank F K = d := by
      have hle1 : Module.finrank F K ≤ d := hmax_d _ hminK
      have hle2 : d ≤ Module.finrank F K := hwP₁ ▸ hmin_d P₁ hP₁U
      omega
    have hKeq : K = IntermediateField.frobeniusPow F E d :=
      (IntermediateField.eq_iff_finrank_eq K _).mpr (hd_eq.trans hdeg_d.symm)
    exact hKeq ▸ hmaxField_d

/-- On a projective line $\mathbb{P}_E(V)$ over finite fields $E / F$, a rank-$n$ linear set
`linearSet E U` has maximum field of linearity `⊥` (the base field $F$) if and only if it admits a
point of weight $1$. -/
theorem isMaxFieldOfLinearity_bot_iff_exists_weight_one [Finite E] [FiniteDimensional E V]
    (hV : Module.finrank E V = 2) {U : Submodule F V}
    (hU : Module.finrank F U = Module.finrank F E) :
    IsMaxFieldOfLinearity F E (linearSet E U) ⊥ ↔
      ∃ P ∈ linearSet E U, linearSetWeight E U P = 1 := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  rw [isMaxFieldOfLinearity_iff_minWeight_eq_finrank hV hU ⊥, IntermediateField.finrank_bot]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun P hP ↦
    (linearSetWeight_pos_iff_mem_linearSet U P).mpr hP, h⟩⟩

/-- Every rank-$n$ defining subspace $U \le V$ on a projective line $\mathbb{P}_E(V)$ is itself
linear over the maximum field of linearity $K$ of `linearSet E U`. -/
theorem isLinearOver_of_isMaxFieldOfLinearity_of_finrank_eq_two [Finite E] [FiniteDimensional E V]
    (hV : Module.finrank E V = 2) {U : Submodule F V}
    (hU : Module.finrank F U = Module.finrank F E) {K : IntermediateField F E}
    (hmax : IsMaxFieldOfLinearity F E (linearSet E U) K) :
    IsLinearOver K U := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  obtain ⟨d, hd1, hmin_d, hmax_d, _⟩ :=
    exists_max_minWeight_of_ne_bot (E := E) (submodule_ne_bot_of_finrank_eq_field hU)
  obtain ⟨_, hlin_d, hmaxField_d⟩ :=
    isLinearOver_and_isMaxFieldOfLinearity_of_finrank_eq_two hV hU hd1 hmin_d hmax_d
  have hKeq : K = IntermediateField.frobeniusPow F E d := hmax.unique hmaxField_d
  exact hKeq ▸ hlin_d

end CsMP

/-! ### 3. Rank Uniqueness on the Projective Line and Sharpness Characterization -/

section RankUniqueness

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

/-- **Rank uniqueness under a weight-$1$ point**: on a projective line $\mathbb{P}_E(V)$ over
finite fields $E / F$, if $\dim_F U = [E : F]$, $L_U$ admits a point of weight $1$, and
$L_U = L_{U'}$, then $\dim_F U' = [E : F]$. -/
theorem finrank_eq_of_linearSet_eq_of_exists_weight_one [Finite E] [FiniteDimensional E V]
    (hV : Module.finrank E V = 2) {U U' : Submodule F V}
    (hU : Module.finrank F U = Module.finrank F E)
    (hw : ∃ P ∈ linearSet E U, linearSetWeight E U P = 1)
    (heq : linearSet E U = linearSet E U') :
    Module.finrank F U' = Module.finrank F E := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  have _ : Finite V := Module.finite_of_finite E
  have hU_ne_univ : linearSet E U ≠ Set.univ :=
    (linearSet_ne_univ_iff_finrank_le (by omega) U).mpr (by rw [hV, hU]; omega)
  have hU'_le : Module.finrank F U' ≤ Module.finrank F E := by
    have hle := (linearSet_ne_univ_iff_finrank_le (by omega) U').mp (heq ▸ hU_ne_univ)
    rw [hV] at hle; omega
  by_contra hne
  have hU'_lt : Module.finrank F U' < Module.finrank F E := lt_of_le_of_ne hU'_le hne
  by_cases hn1 : Module.finrank F E = 1
  · have hU'0 : Module.finrank F U' = 0 := by omega
    have hU'bot : U' = ⊥ := Submodule.finrank_eq_zero.mp hU'0
    obtain ⟨P, hPU, _⟩ := hw
    rw [heq, hU'bot, linearSet_bot] at hPU
    exact hPU
  · have hn2 : 2 ≤ Module.finrank F E := by
      have : 0 < Module.finrank F E := Module.finrank_pos; omega
    have hlower : Nat.card F ^ (Module.finrank F E - 1) + 1 ≤ (linearSet E U).ncard := by
      simpa [hU] using pow_add_one_le_ncard_linearSet_of_weight_one (U := U) (hU ▸ hn2) hw
    have hupper := mul_ncard_linearSet_le (F := F) (E := E) U'
    have hq : 1 < Nat.card F := Finite.one_lt_card
    have hcard_le : (linearSet E U').ncard ≤ (Nat.card F - 1) * (linearSet E U').ncard :=
      Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hq)
    have hpow_le : Nat.card F ^ Module.finrank F U' ≤ Nat.card F ^ (Module.finrank F E - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [← heq] at hupper hcard_le
    omega

/-- **Rank uniqueness on $\mathbb{P}_E(V)$ when the maximum field of linearity is `⊥`**
(Csajbók–Marino–Polverino 2018, Proposition 2.3): if $\dim_E V = 2$, $\dim_F U = [E : F]$,
`IsMaxFieldOfLinearity F E (linearSet E U) ⊥`, and `linearSet E U = linearSet E U'`, then
$\dim_F U' = [E : F]$. -/
theorem finrank_eq_of_linearSet_eq_of_isMaxFieldOfLinearity_bot [Finite E] [FiniteDimensional E V]
    (hV : Module.finrank E V = 2) {U U' : Submodule F V}
    (hU : Module.finrank F U = Module.finrank F E)
    (hmax : IsMaxFieldOfLinearity F E (linearSet E U) ⊥)
    (heq : linearSet E U = linearSet E U') :
    Module.finrank F U' = Module.finrank F E :=
  finrank_eq_of_linearSet_eq_of_exists_weight_one hV hU
    ((isMaxFieldOfLinearity_bot_iff_exists_weight_one hV hU).mp hmax) heq

/-- **Relative rank uniqueness over any maximum field of linearity $K$**: if $\dim_E V = 2$,
$\dim_F U = [E : F]$, `IsMaxFieldOfLinearity F E (linearSet E U) K`, `IsLinearOver K U'`, and
`linearSet E U = linearSet E U'`, then $\dim_F U' = [E : F]$. -/
theorem finrank_eq_of_linearSet_eq_of_isLinearOver_maxField [Finite E] [FiniteDimensional E V]
    (hV : Module.finrank E V = 2) {U U' : Submodule F V}
    (hU : Module.finrank F U = Module.finrank F E) {K : IntermediateField F E}
    (hmax : IsMaxFieldOfLinearity F E (linearSet E U) K)
    (hU'K : IsLinearOver K U')
    (heq : linearSet E U = linearSet E U') :
    Module.finrank F U' = Module.finrank F E := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  have _ : IsScalarTower K E V := ⟨fun c e v ↦ smul_assoc (c : E) e v⟩
  have hUK : IsLinearOver K U := isLinearOver_of_isMaxFieldOfLinearity_of_finrank_eq_two hV hU hmax
  obtain ⟨_, P, hPU, hwP⟩ := (isMaxFieldOfLinearity_iff_minWeight_eq_finrank hV hU K).mp hmax
  let UK : Submodule K V := toSubmoduleOfIsLinearOver hUK
  let U'K : Submodule K V := toSubmoduleOfIsLinearOver hU'K
  have hd_pos : 0 < Module.finrank F K := Module.finrank_pos
  have hdim_UK : Module.finrank K UK = Module.finrank K E := by
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    rw [finrank_mul_finrank_toSubmoduleOfIsLinearOver hUK, hU, Module.finrank_mul_finrank F K E]
  have hwPK : linearSetWeight E UK P = 1 := by
    have hmul := finrank_mul_linearSetWeight_toSubmoduleOfIsLinearOver hUK P
    rw [hwP] at hmul
    exact Nat.eq_of_mul_eq_mul_left hd_pos (hmul.trans (mul_one _).symm)
  have hdim_U'K : Module.finrank K U'K = Module.finrank K E :=
    finrank_eq_of_linearSet_eq_of_exists_weight_one (F := K) (E := E) hV hdim_UK
      ⟨P, hPU, hwPK⟩ heq
  rw [← finrank_mul_finrank_toSubmoduleOfIsLinearOver hU'K, hdim_U'K,
    Module.finrank_mul_finrank F K E]

/-- **Hyperplane rank-drop construction**: in any projective space $\mathbb{P}_E(V)$, if a
nonzero finite-dimensional $F$-subspace $U \le V$ has every point of `linearSet E U` of weight at
least $2$, then there exists an $F$-hyperplane $U' \le U$ of dimension $\dim_F U - 1$ defining
the exact same linear set `linearSet E U' = linearSet E U`. -/
theorem exists_finrank_lt_linearSet_eq_of_two_le_weight {U : Submodule F V} [Module.Finite F U]
    (hU : 1 ≤ Module.finrank F U)
    (hw2 : ∀ P ∈ linearSet E U, 2 ≤ linearSetWeight E U P) :
    ∃ U' : Submodule F V,
      U' ≤ U ∧ Module.finrank F U' = Module.finrank F U - 1 ∧ linearSet E U' = linearSet E U := by
  let b := Module.finBasis F U
  let i₀ : Fin (Module.finrank F U) := ⟨0, by omega⟩
  let φ : U →ₗ[F] F := b.coord i₀
  have hφ_surj : Function.Surjective φ := fun c ↦
    ⟨c • b i₀, by simp [φ, map_smul, b.coord_apply, b.repr_self]⟩
  have hker_dim : Module.finrank F (LinearMap.ker φ) = Module.finrank F U - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self] at hrk
    omega
  let U' : Submodule F V := (LinearMap.ker φ).map U.subtype
  have hU'_le : U' ≤ U := fun v hv ↦ by
    obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hv
    exact u.2
  have hU'_dim : Module.finrank F U' = Module.finrank F U - 1 := by
    rw [← hker_dim]
    exact ((LinearEquiv.ofInjective (U.subtype.comp (LinearMap.ker φ).subtype)
      ((Submodule.subtype_injective U).comp (Submodule.subtype_injective _))).trans
      (LinearEquiv.ofEq _ U' (by
        rw [LinearMap.range_comp, Submodule.range_subtype]))).finrank_eq.symm
  refine ⟨U', hU'_le, hU'_dim, Set.Subset.antisymm (linearSet_mono hU'_le) fun P hPU ↦ ?_⟩
  have _ : Module.Finite F U' := Module.Finite.of_injective (Submodule.inclusion hU'_le)
    (Submodule.inclusion_injective hU'_le)
  rw [← linearSetWeight_pos_iff_mem_linearSet U' P, linearSetWeight_def]
  let WP : Submodule F V := (P.submodule.restrictScalars F) ⊓ U
  have hWP_le : WP ≤ U := inf_le_right
  have _ : Module.Finite F WP := Module.Finite.of_injective (Submodule.inclusion hWP_le)
    (Submodule.inclusion_injective hWP_le)
  have hsup_le : WP ⊔ U' ≤ U := sup_le hWP_le hU'_le
  have hsup_dim : Module.finrank F ↥(WP ⊔ U') ≤ Module.finrank F U :=
    Submodule.finrank_mono hsup_le
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq WP U'
  have hWP_dim : 2 ≤ Module.finrank F WP := hw2 P hPU
  have hinf_eq : WP ⊓ U' = (P.submodule.restrictScalars F) ⊓ U' := by
    rw [inf_assoc, inf_eq_right.mpr hU'_le]
  rw [hinf_eq] at hgrass
  omega

/-- **Exact characterization of rank uniqueness on $\mathbb{P}_E(V)$**: for a rank-$n$ linear set
`linearSet E U` on the projective line $\mathbb{P}_E(V)$ over finite fields $E / F$, its maximum
field of linearity is `⊥` (the base field $F$) if and only if every $F$-subspace $U' \le V$ with
`linearSet E U = linearSet E U'` has dimension $[E : F]$. -/
theorem isMaxFieldOfLinearity_bot_iff_forall_finrank_eq [Finite E] [FiniteDimensional E V]
    (hV : Module.finrank E V = 2) {U : Submodule F V}
    (hU : Module.finrank F U = Module.finrank F E) :
    IsMaxFieldOfLinearity F E (linearSet E U) ⊥ ↔
      ∀ U' : Submodule F V, linearSet E U = linearSet E U' →
        Module.finrank F U' = Module.finrank F E := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  refine ⟨fun hmax U' heq ↦
      finrank_eq_of_linearSet_eq_of_isMaxFieldOfLinearity_bot hV hU hmax heq,
    fun hall ↦ ?_⟩
  rw [isMaxFieldOfLinearity_bot_iff_exists_weight_one hV hU]
  by_contra hno
  push Not at hno
  have hw2 : ∀ P ∈ linearSet E U, 2 ≤ linearSetWeight E U P := fun P hP ↦ by
    have hpos := (linearSetWeight_pos_iff_mem_linearSet U P).mpr hP
    have hne1 := hno P hP
    omega
  have hU1 : 1 ≤ Module.finrank F U := by
    have : 0 < Module.finrank F E := Module.finrank_pos; omega
  obtain ⟨U', _, hU'dim, hU'eq⟩ := exists_finrank_lt_linearSet_eq_of_two_le_weight hU1 hw2
  have hEq := hall U' hU'eq.symm
  omega

end RankUniqueness

/-! ### 4. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

private abbrev GF4 := GaloisField 2 2

private abbrev GF16 := GaloisField 2 4

private noncomputable def frobSqGF4 : GF4 →ₗ[ZMod 2] GF4 where
  toFun x := x ^ 2
  map_add' x y := by
    have _ : CharP GF4 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) GF4).injective 2
    exact add_pow_char x y 2
  map_smul' c x := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow]
    have hc : c ^ 2 = c := by fin_cases c <;> rfl
    rw [hc]

private noncomputable def frobQuadGF16 : GF16 →ₗ[ZMod 2] GF16 where
  toFun x := x ^ 4
  map_add' x y := by
    have _ : CharP GF16 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) GF16).injective 2
    simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using add_pow_char_pow x y 2 2
  map_smul' c x := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow]
    have hc : c ^ 4 = c := by fin_cases c <;> rfl
    rw [hc]

/-- **Positive witness ($d = 1$)**: over `ZMod 2` inside
`ℙ (GaloisField 2 2) (GaloisField 2 2 × GaloisField 2 2)`, the graph of $x \mapsto x^2$ has
dimension $2$, maximum field of linearity `⊥`, and uniquely determined rank. -/
theorem exists_csmp_maxField_bot_galoisField_two_two :
    ∃ U : Submodule (ZMod 2) (GaloisField 2 2 × GaloisField 2 2),
      Module.finrank (ZMod 2) U = 2 ∧
      IsMaxFieldOfLinearity (ZMod 2) (GaloisField 2 2) (linearSet (GaloisField 2 2) U) ⊥ ∧
      ∀ U' : Submodule (ZMod 2) (GaloisField 2 2 × GaloisField 2 2),
        linearSet (GaloisField 2 2) U = linearSet (GaloisField 2 2) U' →
          Module.finrank (ZMod 2) U' = 2 := by
  let U := LinearMap.graph frobSqGF4
  have hdimE : Module.finrank (ZMod 2) GF4 = 2 := GaloisField.finrank 2 two_ne_zero
  have hdimU : Module.finrank (ZMod 2) U = 2 := by rw [finrank_linearMap_graph, hdimE]
  have hV2 : Module.finrank GF4 (GF4 × GF4) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have h1_mem : mk GF4 ((1 : GF4), (1 : GF4)) (by simp) ∈ linearSet GF4 U :=
    (mk_one_mem_linearSet_graph_iff frobSqGF4 1).mpr ⟨1, one_ne_zero, by simp [frobSqGF4]⟩
  have h1_wt : linearSetWeight GF4 U (mk GF4 ((1 : GF4), (1 : GF4)) (by simp)) = 1 := by
    rw [linearSetWeight_graph_mk_one]
    have hker : LinearMap.ker (frobSqGF4 - (1 : GF4) • (LinearMap.id : GF4 →ₗ[ZMod 2] GF4)) =
        Submodule.span (ZMod 2) {(1 : GF4)} := by
      ext x
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, one_smul, sub_eq_zero,
        Submodule.mem_span_singleton, frobSqGF4, LinearMap.coe_mk, AddHom.coe_mk]
      refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
      · rcases mul_eq_zero.mp (by linear_combination hx : x * (x - 1) = 0) with rfl | h1
        · exact ⟨0, by simp⟩
        · exact ⟨1, by rw [one_smul, sub_eq_zero.mp h1]⟩
      · rw [← hc, Algebra.smul_def, mul_one, ← map_pow]
        have hc2 : c ^ 2 = c := by fin_cases c <;> rfl
        rw [hc2]
    rw [hker, finrank_span_singleton (one_ne_zero : (1 : GF4) ≠ 0)]
  have hmax : IsMaxFieldOfLinearity (ZMod 2) GF4 (linearSet GF4 U) ⊥ :=
    (isMaxFieldOfLinearity_bot_iff_exists_weight_one hV2 (hdimU.trans hdimE.symm)).mpr
      ⟨_, h1_mem, h1_wt⟩
  refine ⟨U, hdimU, hmax, fun U' heq ↦ ?_⟩
  exact (finrank_eq_of_linearSet_eq_of_isMaxFieldOfLinearity_bot hV2 (hdimU.trans hdimE.symm)
    hmax heq).trans hdimE

/-- **Counterexample to unguarded rank uniqueness ($d = 2$ on `GaloisField 2 2`)**: the graph of
the identity map on `GaloisField 2 2` has $\dim_{\mathbb{F}_2} U = 2$ and maximum field of
linearity `⊤`, and admits a $1$-dimensional subspace $U'$ with the exact same linear set. -/
theorem exists_csmp_maxField_top_nonunique_rank_galoisField_two_two :
    ∃ U U' : Submodule (ZMod 2) (GaloisField 2 2 × GaloisField 2 2),
      Module.finrank (ZMod 2) U = 2 ∧
      IsMaxFieldOfLinearity (ZMod 2) (GaloisField 2 2) (linearSet (GaloisField 2 2) U) ⊤ ∧
      Module.finrank (ZMod 2) U' = 1 ∧
      linearSet (GaloisField 2 2) U = linearSet (GaloisField 2 2) U' := by
  let idF : GF4 →ₗ[ZMod 2] GF4 := LinearMap.id
  let U := LinearMap.graph idF
  have hdimE : Module.finrank (ZMod 2) GF4 = 2 := GaloisField.finrank 2 two_ne_zero
  have hdimU : Module.finrank (ZMod 2) U = 2 := by rw [finrank_linearMap_graph, hdimE]
  have hV2 : Module.finrank GF4 (GF4 × GF4) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hU_top : IsLinearOver (⊤ : IntermediateField (ZMod 2) GF4) U :=
    (isLinearOver_graph_iff ⊤ idF).mpr fun _ _ _ ↦ rfl
  have h1_mem : mk GF4 ((1 : GF4), (1 : GF4)) (by simp) ∈ linearSet GF4 U :=
    (mk_one_mem_linearSet_graph_iff idF 1).mpr ⟨1, one_ne_zero, by simp [idF]⟩
  have h1_wt : linearSetWeight GF4 U (mk GF4 ((1 : GF4), (1 : GF4)) (by simp)) =
      Module.finrank (ZMod 2) (⊤ : IntermediateField (ZMod 2) GF4) := by
    rw [linearSetWeight_graph_mk_one, one_smul, sub_self, LinearMap.ker_zero, finrank_top,
      IntermediateField.finrank_top']
  have hmax : IsMaxFieldOfLinearity (ZMod 2) GF4 (linearSet GF4 U) ⊤ :=
    isMaxFieldOfLinearity_of_isLinearOver_of_exists_weight_eq hV2 (hdimU.trans hdimE.symm)
      hU_top ⟨_, h1_mem, h1_wt⟩
  have hw2 : ∀ P ∈ linearSet GF4 U, 2 ≤ linearSetWeight GF4 U P := fun P hP ↦ by
    have hle := ((isMaxFieldOfLinearity_iff_minWeight_eq_finrank hV2
      (hdimU.trans hdimE.symm) ⊤).mp hmax).1 P hP
    rwa [IntermediateField.finrank_top', hdimE] at hle
  obtain ⟨U', _, hU'dim, hU'eq⟩ :=
    exists_finrank_lt_linearSet_eq_of_two_le_weight (by rw [hdimU]; omega) hw2
  exact ⟨U, U', hdimU, hmax, by rw [hU'dim, hdimU], hU'eq.symm⟩

/-- **Non-singleton counterexample to unguarded rank uniqueness ($d = 2 \mid 4$ on
`GaloisField 2 4`)**: the graph of $x \mapsto x^4$ has $\dim_{\mathbb{F}_2} U = 4$, maximum field
of linearity `IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 4) 2` (degree $2$), size
$|L_U| \ge 5 > 1$, and admits a $3$-dimensional subspace $U'$ with
`linearSet (GaloisField 2 4) U = linearSet (GaloisField 2 4) U'`. -/
theorem exists_nonSingleton_nonunique_rank_galoisField_two_four :
    ∃ U U' : Submodule (ZMod 2) (GaloisField 2 4 × GaloisField 2 4),
      Module.finrank (ZMod 2) U = 4 ∧
      IsMaxFieldOfLinearity (ZMod 2) (GaloisField 2 4) (linearSet (GaloisField 2 4) U)
        (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 4) 2) ∧
      5 ≤ (linearSet (GaloisField 2 4) U).ncard ∧
      Module.finrank (ZMod 2) U' = 3 ∧
      linearSet (GaloisField 2 4) U = linearSet (GaloisField 2 4) U' := by
  let K : IntermediateField (ZMod 2) GF16 := IntermediateField.frobeniusPow (ZMod 2) GF16 2
  let U := LinearMap.graph frobQuadGF16
  have hdimE : Module.finrank (ZMod 2) GF16 = 4 := GaloisField.finrank 2 (by norm_num)
  have hdimU : Module.finrank (ZMod 2) U = 4 := by rw [finrank_linearMap_graph, hdimE]
  have hdimK : Module.finrank (ZMod 2) K = 2 := by
    rw [IntermediateField.finrank_frobeniusPow_of_dvd (by rw [hdimE]; norm_num)]
  have hV2 : Module.finrank GF16 (GF16 × GF16) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hUK : IsLinearOver K U := (isLinearOver_graph_iff K frobQuadGF16).mpr fun c hc x ↦ by
    have hc4 : c ^ 4 = c := by
      simpa [K, IntermediateField.mem_frobeniusPow, Nat.card_zmod] using hc
    change (c * x) ^ 4 = c * x ^ 4
    rw [mul_pow, hc4]
  have h1_mem : mk GF16 ((1 : GF16), (1 : GF16)) (by simp) ∈ linearSet GF16 U :=
    (mk_one_mem_linearSet_graph_iff frobQuadGF16 1).mpr ⟨1, one_ne_zero, by simp [frobQuadGF16]⟩
  have h1_wt : linearSetWeight GF16 U (mk GF16 ((1 : GF16), (1 : GF16)) (by simp)) =
      Module.finrank (ZMod 2) K := by
    rw [linearSetWeight_graph_mk_one]
    have hker : LinearMap.ker (frobQuadGF16 - (1 : GF16) • (LinearMap.id : GF16 →ₗ[ZMod 2] GF16)) =
        K.toSubmodule := by
      ext x
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, one_smul, sub_eq_zero,
        frobQuadGF16, LinearMap.coe_mk, AddHom.coe_mk]
      change x ^ 4 = x ↔ x ∈ K
      rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]
      norm_num
    rw [hker]; rfl
  have hmax : IsMaxFieldOfLinearity (ZMod 2) GF16 (linearSet GF16 U) K :=
    isMaxFieldOfLinearity_of_isLinearOver_of_exists_weight_eq hV2 (hdimU.trans hdimE.symm)
      hUK ⟨_, h1_mem, h1_wt⟩
  have hcard5 : 5 ≤ (linearSet GF16 U).ncard := by
    have hlow := pow_sub_add_one_le_ncard_linearSet_of_isLinearOver hUK
      (by rw [hdimU, hdimK]) ⟨_, h1_mem, h1_wt⟩
    rw [hdimU, hdimK, Nat.card_zmod] at hlow
    norm_num at hlow
    exact hlow
  have hw2 : ∀ P ∈ linearSet GF16 U, 2 ≤ linearSetWeight GF16 U P := fun P hP ↦ by
    have hle := ((isMaxFieldOfLinearity_iff_minWeight_eq_finrank hV2
      (hdimU.trans hdimE.symm) K).mp hmax).1 P hP
    rwa [hdimK] at hle
  obtain ⟨U', _, hU'dim, hU'eq⟩ :=
    exists_finrank_lt_linearSet_eq_of_two_le_weight (by rw [hdimU]; omega) hw2
  exact ⟨U, U', hdimU, hmax, hcard5, by rw [hU'dim, hdimU], hU'eq.symm⟩

end Witnesses

/-! ### 5. Weight-At-Least-Two Subfield-Span Extension Conjecture and Conditional Corollaries -/

/-- Object-wise subfield-span linear-set extension property over a finite field extension $E / F$:
an $F$-submodule $U \le V$ satisfies `HasSubfieldSpanExtension E U w` if there exists a divisor
$d \mid [E : F]$ with $w \le d$ such that replacing $U$ by its Frobenius-power intermediate-field
span `spanIntermediateField (IntermediateField.frobeniusPow F E d) U` leaves `linearSet E U`
unchanged. -/
def HasSubfieldSpanExtension (E : Type*) [Field E] {F V : Type*} [Field F] [Algebra F E]
    [Finite E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    (U : Submodule F V) (w : ℕ) : Prop :=
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  ∃ d : ℕ, w ≤ d ∧ d ∣ Module.finrank F E ∧
    linearSet E U = linearSet E (spanIntermediateField (IntermediateField.frobeniusPow F E d) U)

/-- Open conjecture for weight-$\ge 2$ subfield-span linear-set extension on $(F, E, V)$: when
$V$ is finite-dimensional over $E$ and $[E : F] \le |F|$, every nonzero proper-rank $F$-subspace
$U \le V$ ($\dim_F U \le (\dim_E V - 1)[E : F]$) whose linear set has minimum point weight at least
$w \ge 2$ satisfies `HasSubfieldSpanExtension E U w`. -/
def SubfieldSpanExtensionConjectureFor (F E V : Type*) [Field F] [Field E] [Algebra F E]
    [Finite E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] : Prop :=
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  FiniteDimensional E V → Module.finrank F E ≤ Nat.card F →
    ∀ (U : Submodule F V) (w : ℕ), U ≠ ⊥ →
      Module.finrank F U ≤ (Module.finrank E V - 1) * Module.finrank F E →
      2 ≤ w → (∀ P ∈ linearSet E U, w ≤ linearSetWeight E U P) →
      HasSubfieldSpanExtension E U w

section SubfieldSpanHelpers

variable {F E V W : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [AddCommGroup W] [Module F W] [Module E W] [IsScalarTower F E W]

private lemma spanIntermediateField_map_linearEquiv
    (e : V ≃ₗ[E] W) (K : IntermediateField F E) (U : Submodule F V) :
    spanIntermediateField K (U.map (e.restrictScalars F).toLinearMap) =
      (spanIntermediateField K U).map (e.restrictScalars F).toLinearMap := by
  ext w
  rw [spanIntermediateField_def, spanIntermediateField_def, Submodule.restrictScalars_mem,
    Submodule.mem_map]
  change w ∈ Submodule.span K ((e.restrictScalars K).toLinearMap '' (U : Set V)) ↔
    ∃ u ∈ Submodule.span K (U : Set V), e u = w
  rw [← Submodule.map_span]
  rfl

private lemma linearSet_restrictScalars_eq_coe_projectivization (M : Submodule E V) :
    linearSet E (M.restrictScalars F) = (M.projectivization : Set (ℙ E V)) := by
  ext P
  induction P using ind with | h v hv =>
  rw [mk_mem_linearSet_iff hv, SetLike.mem_coe, Submodule.mk_mem_projectivization_iff]
  refine ⟨fun ⟨c, hc0, hcv⟩ ↦ ?_, fun hvM ↦ ⟨1, one_ne_zero, by simpa using hvM⟩⟩
  have h1 : c⁻¹ • (c • v) ∈ M := M.smul_mem c⁻¹ hcv
  rwa [inv_smul_smul₀ hc0] at h1

private lemma spanIntermediateField_top_eq_span (U : Submodule F V) :
    spanIntermediateField (⊤ : IntermediateField F E) U =
      (Submodule.span E (U : Set V)).restrictScalars F := by
  ext v
  rw [spanIntermediateField_def, Submodule.restrictScalars_mem, Submodule.restrictScalars_mem]
  refine ⟨fun hv ↦ Submodule.span_induction (fun _ hx ↦ Submodule.subset_span hx)
      (zero_mem _) (fun _ _ _ _ ↦ add_mem)
      (fun c _ _ hx ↦ (Submodule.span E (U : Set V)).smul_mem (c : E) hx) hv,
    fun hv ↦ Submodule.span_induction (fun _ hx ↦ Submodule.subset_span hx)
      (zero_mem _) (fun _ _ _ _ ↦ add_mem)
      (fun c _ _ hx ↦ (Submodule.span (⊤ : IntermediateField F E) (U : Set V)).smul_mem
        ⟨c, IntermediateField.mem_top⟩ hx) hv⟩

end SubfieldSpanHelpers

section HasSubfieldSpanExtensionAPI

variable {F E V W : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [AddCommGroup W] [Module F W] [Module E W] [IsScalarTower F E W]

/-- Definitional unfolding of `Projectivization.HasSubfieldSpanExtension`. -/
theorem hasSubfieldSpanExtension_def (U : Submodule F V) (w : ℕ) :
    HasSubfieldSpanExtension E U w =
      (let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
      ∃ d : ℕ, w ≤ d ∧ d ∣ Module.finrank F E ∧
        linearSet E U =
          linearSet E (spanIntermediateField (IntermediateField.frobeniusPow F E d) U)) := rfl

/-- Characterization of `Projectivization.HasSubfieldSpanExtension`. -/
@[simp, grind =]
theorem hasSubfieldSpanExtension_iff [Finite F] {U : Submodule F V} {w : ℕ} :
    HasSubfieldSpanExtension E U w ↔
      ∃ d : ℕ, w ≤ d ∧ d ∣ Module.finrank F E ∧
        linearSet E U =
          linearSet E (spanIntermediateField (IntermediateField.frobeniusPow F E d) U) := by
  have hF : Finite.of_injective _ (algebraMap F E).injective = ‹Finite F› := Subsingleton.elim _ _
  rw [hasSubfieldSpanExtension_def, hF]

/-- Equivariance of `HasSubfieldSpanExtension` under an $E$-linear isomorphism `e : V ≃ₗ[E] W`. -/
theorem hasSubfieldSpanExtension_map_linearEquiv_iff
    (e : V ≃ₗ[E] W) {U : Submodule F V} {w : ℕ} :
    HasSubfieldSpanExtension E (U.map (e.restrictScalars F).toLinearMap) w ↔
      HasSubfieldSpanExtension E U w := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  rw [hasSubfieldSpanExtension_iff, hasSubfieldSpanExtension_iff]
  refine exists_congr fun d ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [spanIntermediateField_map_linearEquiv, ← linearSet_map_linearEquiv,
    ← linearSet_map_linearEquiv, (mapEquiv e).injective.image_injective.eq_iff]

end HasSubfieldSpanExtensionAPI

section SubfieldSpanConjectureAPI

variable {F E V W : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [AddCommGroup W] [Module F W] [Module E W] [IsScalarTower F E W]

/-- Definitional unfolding of `Projectivization.SubfieldSpanExtensionConjectureFor`. -/
theorem subfieldSpanExtensionConjectureFor_def :
    SubfieldSpanExtensionConjectureFor F E V =
      (let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
      FiniteDimensional E V → Module.finrank F E ≤ Nat.card F →
        ∀ (U : Submodule F V) (w : ℕ), U ≠ ⊥ →
          Module.finrank F U ≤ (Module.finrank E V - 1) * Module.finrank F E →
          2 ≤ w → (∀ P ∈ linearSet E U, w ≤ linearSetWeight E U P) →
          HasSubfieldSpanExtension E U w) := rfl

/-- Characterization of `Projectivization.SubfieldSpanExtensionConjectureFor`. -/
@[simp, grind =]
theorem subfieldSpanExtensionConjectureFor_iff [Finite F] [FiniteDimensional E V] :
    SubfieldSpanExtensionConjectureFor F E V ↔
      (Module.finrank F E ≤ Nat.card F →
        ∀ (U : Submodule F V) (w : ℕ), U ≠ ⊥ →
          Module.finrank F U ≤ (Module.finrank E V - 1) * Module.finrank F E →
          2 ≤ w → (∀ P ∈ linearSet E U, w ≤ linearSetWeight E U P) →
          HasSubfieldSpanExtension E U w) := by
  have hF : Finite.of_injective _ (algebraMap F E).injective = ‹Finite F› := Subsingleton.elim _ _
  rw [subfieldSpanExtensionConjectureFor_def, hF]
  exact ⟨fun h ↦ h ‹FiniteDimensional E V›, fun h _ ↦ h⟩

private lemma subfieldSpanExtensionConjectureFor_of_linearEquiv (e : V ≃ₗ[E] W)
    (hV : SubfieldSpanExtensionConjectureFor F E V) :
    SubfieldSpanExtensionConjectureFor F E W := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  rw [subfieldSpanExtensionConjectureFor_def]
  dsimp only
  intro hfdW
  have _ : FiniteDimensional E W := hfdW
  have _ : FiniteDimensional E V := Module.Finite.equiv e.symm
  rw [subfieldSpanExtensionConjectureFor_iff] at hV
  intro hn U w hU hdim hw2 hwt
  let U' : Submodule F V := U.map (e.symm.restrictScalars F).toLinearMap
  have hmap : U'.map (e.restrictScalars F).toLinearMap = U := by
    ext x; simp [U']
  have hU' : U' ≠ ⊥ := fun hb ↦ hU (by rw [← hmap, hb, Submodule.map_bot])
  have hdim' : Module.finrank F U' ≤ (Module.finrank E V - 1) * Module.finrank F E := by
    rwa [LinearEquiv.finrank_map_eq (e.symm.restrictScalars F) U, e.finrank_eq]
  have hwt' : ∀ P ∈ linearSet E U', w ≤ linearSetWeight E U' P := fun P hP ↦ by
    have hmem : mapEquiv e P ∈ linearSet E U := by
      rw [← hmap, ← linearSet_map_linearEquiv]
      exact Set.mem_image_of_mem _ hP
    have hle := hwt (mapEquiv e P) hmem
    rwa [← hmap, linearSetWeight_map_linearEquiv] at hle
  have hext := (hasSubfieldSpanExtension_map_linearEquiv_iff e).mpr
    (hV hn U' w hU' hdim' hw2 hwt')
  rwa [hmap] at hext

/-- Transport of `SubfieldSpanExtensionConjectureFor` across an $E$-linear equivalence
`e : V ≃ₗ[E] W`. -/
theorem subfieldSpanExtensionConjectureFor_congr (e : V ≃ₗ[E] W) :
    SubfieldSpanExtensionConjectureFor F E V ↔ SubfieldSpanExtensionConjectureFor F E W :=
  ⟨subfieldSpanExtensionConjectureFor_of_linearEquiv e,
    subfieldSpanExtensionConjectureFor_of_linearEquiv e.symm⟩

end SubfieldSpanConjectureAPI

section SubfieldSpanSpecialCases

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

/-- **Unconditional single-point / $1$-dimensional $E$-span case**: in any finite-dimensional
$E$-space $V$, when $U \ne \bot$, $\dim_E \mathrm{span}_E(U) \le 1$, and every point of
`linearSet E U` has weight at least $w$, `HasSubfieldSpanExtension E U w` holds unconditionally
(taking $d = [E : F]$). -/
theorem hasSubfieldSpanExtension_of_finrank_span_le_one [Finite F] [Finite E]
    [FiniteDimensional E V] {U : Submodule F V} {w : ℕ}
    (hU : U ≠ ⊥) (hspan : Module.finrank E (Submodule.span E (U : Set V)) ≤ 1)
    (hwt : ∀ P ∈ linearSet E U, w ≤ linearSetWeight E U P) :
    HasSubfieldSpanExtension E U w := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  let P₀ : ℙ E V := mk E u hu0
  have hP₀U : P₀ ∈ linearSet E U := ⟨u, huU, hu0, rfl⟩
  have hw_le_n : w ≤ Module.finrank F E :=
    (hwt P₀ hP₀U).trans (linearSetWeight_le_finrank_field U P₀)
  let M : Submodule E V := Submodule.span E (U : Set V)
  have hle_M : E ∙ u ≤ M :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span huU))
  have hM_eq : E ∙ u = M := Submodule.eq_of_le_of_finrank_eq hle_M <| by
    have h1 : Module.finrank E (E ∙ u) = 1 := finrank_span_singleton hu0
    have hle : 1 ≤ Module.finrank E M := h1 ▸ Submodule.finrank_mono hle_M
    have hle' : Module.finrank E M ≤ 1 := hspan
    omega
  have hfrob_top : IntermediateField.frobeniusPow F E (Module.finrank F E) = ⊤ := by
    rw [← (IntermediateField.finrank_top' :
      Module.finrank F (⊤ : IntermediateField F E) = Module.finrank F E),
      IntermediateField.frobeniusPow_finrank]
  rw [hasSubfieldSpanExtension_iff]
  refine ⟨Module.finrank F E, hw_le_n, dvd_rfl, ?_⟩
  rw [hfrob_top, spanIntermediateField_top_eq_span]
  refine Set.Subset.antisymm (linearSet_mono (fun _ hx ↦ Submodule.subset_span hx)) fun P hPM ↦ ?_
  rw [linearSet_restrictScalars_eq_coe_projectivization] at hPM
  have hleP : P.submodule ≤ E ∙ u := by
    rw [hM_eq]
    exact (Submodule.mem_projectivization_iff_submodule_le M P).mp hPM
  have heqP : P = P₀ := by
    induction P using ind with | h v hv =>
    have hv_mem : v ∈ E ∙ u := hleP <| by
      rw [submodule_mk]; exact Submodule.mem_span_singleton_self v
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_mem
    exact (mk_eq_mk_iff' E _ _ hv hu0).mpr ⟨c, rfl⟩
  exact heqP ▸ hP₀U

/-- **Unconditional projective-line case**: in $\mathbb{P}_E(V)$ with $\dim_E V = 2$ and
$\dim_F U = [E : F]$, `HasSubfieldSpanExtension E U w` holds unconditionally (without any
$[E : F] \le |F|$ bound) whenever every point of `linearSet E U` has weight at least $w$. -/
theorem hasSubfieldSpanExtension_of_finrank_eq_two [Finite F] [Finite E] [FiniteDimensional E V]
    (hV : Module.finrank E V = 2) {U : Submodule F V}
    (hU : Module.finrank F U = Module.finrank F E) {w : ℕ}
    (hwt : ∀ P ∈ linearSet E U, w ≤ linearSetWeight E U P) :
    HasSubfieldSpanExtension E U w := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  obtain ⟨d, hd1, hmin_d, hmax_d, P₀, hP₀U, hwP₀⟩ :=
    exists_max_minWeight_of_ne_bot (E := E) (submodule_ne_bot_of_finrank_eq_field hU)
  obtain ⟨hdvd, hlin, _⟩ :=
    isLinearOver_and_isMaxFieldOfLinearity_of_finrank_eq_two hV hU hd1 hmin_d hmax_d
  exact hasSubfieldSpanExtension_iff.mpr
    ⟨d, hwP₀ ▸ hwt P₀ hP₀U, hdvd, by rw [spanIntermediateField_eq_self_iff.mpr hlin]⟩

/-- **Unconditional low-dimension ambient case**: `SubfieldSpanExtensionConjectureFor F E V` holds
unconditionally whenever $\dim_E V \le 1$. -/
theorem subfieldSpanExtensionConjectureFor_of_finrank_le_one [Finite E] [FiniteDimensional E V]
    (hV : Module.finrank E V ≤ 1) :
    SubfieldSpanExtensionConjectureFor F E V := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  rw [subfieldSpanExtensionConjectureFor_iff]
  intro _ U _ hU hdim _ _
  have h0 : (Module.finrank E V - 1) * Module.finrank F E = 0 := by
    rw [Nat.sub_eq_zero_of_le hV, zero_mul]
  have hU0 : Module.finrank F U = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hdim)
  exact (hU (Submodule.finrank_eq_zero.mp hU0)).elim

/-- **Unconditional rank-$\le 3$ case**: in any finite-dimensional $E$-space $V$, if $U \ne \bot$,
$\dim_F U \le 3$, $2 \le w$, and every point of `linearSet E U` has weight at least $w$, then
`HasSubfieldSpanExtension E U w` holds unconditionally. -/
theorem hasSubfieldSpanExtension_of_finrank_le_three [Finite F] [Finite E] [FiniteDimensional E V]
    {U : Submodule F V} {w : ℕ} (hU : U ≠ ⊥) (hdim : Module.finrank F U ≤ 3)
    (hw2 : 2 ≤ w) (hwt : ∀ P ∈ linearSet E U, w ≤ linearSetWeight E U P) :
    HasSubfieldSpanExtension E U w := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  have hsub : (linearSet E U).Subsingleton := fun P hPU Q hQU ↦ by
    by_contra hne
    let A : Submodule F V := (P.submodule.restrictScalars F) ⊓ U
    let B : Submodule F V := (Q.submodule.restrictScalars F) ⊓ U
    have hinfAB : A ⊓ B = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro v ⟨⟨hvP, _⟩, ⟨hvQ, _⟩⟩
      by_contra hv0
      have hPv : mk E v hv0 = P := by
        induction P using ind with | h p hp =>
        rw [SetLike.mem_coe, Submodule.restrictScalars_mem, submodule_mk] at hvP
        exact (mk_eq_mk_iff_mem_span hv0 hp).mpr hvP
      have hQv : mk E v hv0 = Q := by
        induction Q using ind with | h q hq =>
        rw [SetLike.mem_coe, Submodule.restrictScalars_mem, submodule_mk] at hvQ
        exact (mk_eq_mk_iff_mem_span hv0 hq).mpr hvQ
      exact hne (hPv.symm.trans hQv)
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A B
    have hleU : A ⊔ B ≤ U := sup_le inf_le_right inf_le_right
    have hsup : Module.finrank F ↥(A ⊔ B) ≤ Module.finrank F U := Submodule.finrank_mono hleU
    have hA : 2 ≤ Module.finrank F A := hw2.trans (hwt P hPU)
    have hB : 2 ≤ Module.finrank F B := hw2.trans (hwt Q hQU)
    rw [hinfAB, finrank_bot] at hgrass
    omega
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  have hspan_eq : Submodule.span E (U : Set V) = E ∙ u := by
    refine le_antisymm (Submodule.span_le.mpr fun v hvU ↦ ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span huU)))
    by_cases hv0 : v = 0
    · subst hv0; exact zero_mem _
    · have hvP : mk E v hv0 = mk E u hu0 :=
        hsub ⟨v, hvU, hv0, rfl⟩ ⟨u, huU, hu0, rfl⟩
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff' E _ _ hv0 hu0).mp hvP
      exact Submodule.mem_span_singleton.mpr ⟨c, hc⟩
  have hspan_le : Module.finrank E (Submodule.span E (U : Set V)) ≤ 1 := by
    rw [hspan_eq, finrank_span_singleton hu0]
  exact hasSubfieldSpanExtension_of_finrank_span_le_one hU hspan_le hwt

/-- **Sharpness of `U ≠ ⊥` (negative witness)**: for $U = \bot$ inside
`Fin 2 → GaloisField 2 2` over `ZMod 2` with $w = 3$, every point of `linearSet (GaloisField 2 2) ⊥`
vacuously has weight $\ge 3$, yet `HasSubfieldSpanExtension (GaloisField 2 2) ⊥ 3` is false. -/
theorem not_hasSubfieldSpanExtension_bot_galoisField_two_two :
    (∀ P ∈ linearSet (GaloisField 2 2) (⊥ : Submodule (ZMod 2) (Fin 2 → GaloisField 2 2)),
      3 ≤ linearSetWeight (GaloisField 2 2)
        (⊥ : Submodule (ZMod 2) (Fin 2 → GaloisField 2 2)) P) ∧
    ¬ HasSubfieldSpanExtension (GaloisField 2 2)
      (⊥ : Submodule (ZMod 2) (Fin 2 → GaloisField 2 2)) 3 := by
  refine ⟨fun P hP ↦ by simp at hP, fun h ↦ ?_⟩
  obtain ⟨d, hd3, hdvd, _⟩ := hasSubfieldSpanExtension_iff.mp h
  have hdim : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 two_ne_zero
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) (hdim ▸ hdvd)
  omega

/-- **Positive `[Nontrivial]` witness on `GaloisField 2 2`**: there exists a nonzero $\mathbb{F}_2$-
subspace $U$ of `Fin 2 → GaloisField 2 2` with every point of weight $\ge 2$ satisfying
`HasSubfieldSpanExtension (GaloisField 2 2) U 2`. -/
theorem exists_hasSubfieldSpanExtension_galoisField_two_two :
    ∃ U : Submodule (ZMod 2) (Fin 2 → GaloisField 2 2), U ≠ ⊥ ∧
      (∀ P ∈ linearSet (GaloisField 2 2) U, 2 ≤ linearSetWeight (GaloisField 2 2) U P) ∧
      HasSubfieldSpanExtension (GaloisField 2 2) U 2 := by
  let v₀ : Fin 2 → GaloisField 2 2 := ![1, 0]
  have hv₀ : v₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  let M : Submodule (GaloisField 2 2) (Fin 2 → GaloisField 2 2) := GaloisField 2 2 ∙ v₀
  let U : Submodule (ZMod 2) (Fin 2 → GaloisField 2 2) := M.restrictScalars (ZMod 2)
  have hU : U ≠ ⊥ := fun hb ↦ hv₀ ((Submodule.mem_bot (R := ZMod 2)).mp
    (hb ▸ (Submodule.mem_span_singleton_self v₀ : v₀ ∈ U)))
  have hwt : ∀ P ∈ linearSet (GaloisField 2 2) U, 2 ≤ linearSetWeight (GaloisField 2 2) U P := by
    intro P hP
    rw [linearSet_restrictScalars_eq_coe_projectivization] at hP
    have hle : P.submodule ≤ M :=
      (Submodule.mem_projectivization_iff_submodule_le M P).mp hP
    have hinf : (P.submodule.restrictScalars (ZMod 2)) ⊓ U =
        P.submodule.restrictScalars (ZMod 2) :=
      inf_eq_left.mpr fun _ hx ↦ hle hx
    rw [linearSetWeight_def, hinf]
    have hmul := Module.finrank_mul_finrank (ZMod 2) (GaloisField 2 2) P.submodule
    rw [P.finrank_submodule, mul_one, GaloisField.finrank 2 two_ne_zero] at hmul
    exact hmul.le
  have hspan : Module.finrank (GaloisField 2 2)
      (Submodule.span (GaloisField 2 2) (U : Set (Fin 2 → GaloisField 2 2))) ≤ 1 := by
    have heq : Submodule.span (GaloisField 2 2) (U : Set _) = M := Submodule.span_eq M
    rw [heq, finrank_span_singleton hv₀]
  exact ⟨U, hU, hwt, hasSubfieldSpanExtension_of_finrank_span_le_one hU hspan hwt⟩

end SubfieldSpanSpecialCases

section SubfieldSpanConditional

variable {F E V : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

/-- **Conditional weight-$1$ point existence**: assuming `SubfieldSpanExtensionConjectureFor F E V`
and $[E : F] \le |F|$, every nonzero proper-rank $F$-subspace $U \le V$ whose linear set has
maximum field of linearity `⊥` admits a projective point of weight $1$. -/
theorem exists_weight_one_of_isMaxFieldOfLinearity_bot [FiniteDimensional E V]
    (hconj : SubfieldSpanExtensionConjectureFor F E V)
    (hn : Module.finrank F E ≤ Nat.card F) {U : Submodule F V} (hU : U ≠ ⊥)
    (hdim : Module.finrank F U ≤ (Module.finrank E V - 1) * Module.finrank F E)
    (hmax : IsMaxFieldOfLinearity F E (linearSet E U) ⊥) :
    ∃ P ∈ linearSet E U, linearSetWeight E U P = 1 := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  rw [subfieldSpanExtensionConjectureFor_iff] at hconj
  by_contra hno
  push Not at hno
  have hw2 : ∀ P ∈ linearSet E U, 2 ≤ linearSetWeight E U P := fun P hP ↦ by
    have hpos := (linearSetWeight_pos_iff_mem_linearSet U P).mpr hP
    have hne1 := hno P hP
    omega
  obtain ⟨d, hd2, hdvd, heq⟩ :=
    hasSubfieldSpanExtension_iff.mp (hconj hn U 2 hU hdim le_rfl hw2)
  let K : IntermediateField F E := IntermediateField.frobeniusPow F E d
  have hKL : IsIntermediateFieldLinearSet K (linearSet E U) :=
    isIntermediateFieldLinearSet_iff_exists_isLinearOver.mpr
      ⟨spanIntermediateField K U, isLinearOver_spanIntermediateField K U, heq.symm⟩
  have hle : Module.finrank F K ≤ 1 := by
    simpa only [IntermediateField.finrank_bot] using hmax.2 K hKL
  rw [IntermediateField.finrank_frobeniusPow_of_dvd hdvd] at hle
  omega

/-- **Conditional De Beule–Van de Voorde lower bound under `IsMaxFieldOfLinearity ... ⊥`**:
assuming `SubfieldSpanExtensionConjectureFor F E V` and $[E : F] \le |F|$, if $2 \le \dim_F U \le
(\dim_E V - 1)[E : F]$ and `linearSet E U` has maximum field of linearity `⊥`, then
$|F|^{\dim_F U - 1} + 1 \le |L_U|$. -/
theorem pow_add_one_le_ncard_linearSet_of_isMaxFieldOfLinearity_bot [FiniteDimensional E V]
    (hconj : SubfieldSpanExtensionConjectureFor F E V)
    (hn : Module.finrank F E ≤ Nat.card F) {U : Submodule F V}
    (hk2 : 2 ≤ Module.finrank F U)
    (hdim : Module.finrank F U ≤ (Module.finrank E V - 1) * Module.finrank F E)
    (hmax : IsMaxFieldOfLinearity F E (linearSet E U) ⊥) :
    Nat.card F ^ (Module.finrank F U - 1) + 1 ≤ (linearSet E U).ncard := by
  have hU : U ≠ ⊥ := fun hb ↦ by
    have h0 : Module.finrank F U = 0 := hb ▸ finrank_bot F V
    omega
  exact pow_add_one_le_ncard_linearSet_of_weight_one hk2
    (exists_weight_one_of_isMaxFieldOfLinearity_bot hconj hn hU hdim hmax)

/-- **Conditional higher-dimensional minimum-size bound under `IsMaxFieldOfLinearity ... ⊥`**:
assuming `SubfieldSpanExtensionConjectureFor F E V`, $[E : F] \le |F|$, $2 \le \dim_E V$, $2 \le k$,
$\dim_F U = (\dim_E V - 2)[E : F] + k \le (\dim_E V - 1)[E : F]$, and maximum field of linearity
`⊥`, one has $|F|^{(\dim_E V - 2)[E : F] + k - 1} + \mathrm{qSum}(|E|, \dim_E V - 1) \le |L_U|$. -/
theorem pow_add_qSum_le_ncard_linearSet_of_isMaxFieldOfLinearity_bot [FiniteDimensional E V]
    (hconj : SubfieldSpanExtensionConjectureFor F E V)
    (hn : Module.finrank F E ≤ Nat.card F) (hr : 2 ≤ Module.finrank E V)
    {k : ℕ} (hk : 2 ≤ k) {U : Submodule F V}
    (hU_eq : Module.finrank F U = (Module.finrank E V - 2) * Module.finrank F E + k)
    (hdim : Module.finrank F U ≤ (Module.finrank E V - 1) * Module.finrank F E)
    (hmax : IsMaxFieldOfLinearity F E (linearSet E U) ⊥) :
    Nat.card F ^ ((Module.finrank E V - 2) * Module.finrank F E + k - 1) +
        qSum (Nat.card E) (Module.finrank E V - 1) ≤
      (linearSet E U).ncard := by
  have hU : U ≠ ⊥ := fun hb ↦ by
    have h0 : Module.finrank F U = 0 := hb ▸ finrank_bot F V
    omega
  exact pow_add_qSum_le_ncard_linearSet_of_weight_one hr hk hU_eq
    (exists_weight_one_of_isMaxFieldOfLinearity_bot hconj hn hU hdim hmax)

/-- **Conditional prime-degree projective-subspace rigidity**: assuming
`SubfieldSpanExtensionConjectureFor F E V`, prime extension degree $[E : F]$, and $[E : F] \le |F|$,
every proper-rank $F$-subspace $U \le V$ whose linear set has minimum point weight at least $2$
defines an $E$-projective subspace `H' : Subspace E V` (`linearSet E U = H'`). -/
theorem exists_subspace_eq_linearSet_of_prime_finrank [FiniteDimensional E V]
    (hconj : SubfieldSpanExtensionConjectureFor F E V)
    (hprime : (Module.finrank F E).Prime)
    (hn : Module.finrank F E ≤ Nat.card F) {U : Submodule F V}
    (hdim : Module.finrank F U ≤ (Module.finrank E V - 1) * Module.finrank F E)
    (hw2 : ∀ P ∈ linearSet E U, 2 ≤ linearSetWeight E U P) :
    ∃ H' : Subspace E V, linearSet E U = (H' : Set (ℙ E V)) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  rw [subfieldSpanExtensionConjectureFor_iff] at hconj
  by_cases hU : U = ⊥
  · exact ⟨⊥, by rw [hU, linearSet_bot, Subspace.bot_coe]⟩
  · obtain ⟨d, hd2, hdvd, heq⟩ :=
      hasSubfieldSpanExtension_iff.mp (hconj hn U 2 hU hdim le_rfl hw2)
    have hdn : d = Module.finrank F E :=
      (hprime.eq_one_or_self_of_dvd d hdvd).resolve_left (by omega)
    have hfrob_top : IntermediateField.frobeniusPow F E d = ⊤ := by
      rw [hdn, ← (IntermediateField.finrank_top' :
        Module.finrank F (⊤ : IntermediateField F E) = Module.finrank F E),
        IntermediateField.frobeniusPow_finrank]
    refine ⟨(Submodule.span E (U : Set V)).projectivization, ?_⟩
    rw [heq, hfrob_top, spanIntermediateField_top_eq_span,
      linearSet_restrictScalars_eq_coe_projectivization]

end SubfieldSpanConditional

end Projectivization
