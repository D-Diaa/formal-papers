module

public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.GorensteinAlgebra
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.QuotSMulTop

/-!
# Ihara Degeneracy Duality, DVR Saturation, Ribet Congruences, and Sharpness

Under standard Lean axioms, building on `IharaCongruenceLemma.GorensteinAlgebra`, this module
establishes:
1. Vector-space degeneracy duality (`degeneracy_injective_iff_dual_surjective`) equating
   mod-$\varpi$ degeneracy injectivity with surjectivity of the dual degeneracy map,
2. Ribet's $\varpi$-saturation and direct-summand criterion over discrete valuation rings
   (`mod_uniformizer_injective_iff_quotient_torsionFree`,
   `mod_uniformizer_injective_iff_exists_isCompl`),
3. Ribet's congruence existence theorem (`multiplicity_one_level_raising_congruence`) and Wiles's
   Gorenstein numerical divisibility (`gorenstein_level_raising_dvd_dualGen`), together with a
   simultaneous $p$-adic witness over $\mathbb{Z}_p$ (`padic_ribet_congruence_witness`), and
4. Both sharpness counterexamples: non-Gorensteinness and failure of dual multiplicity one on the
   rank-$3$ triple congruence fiber product (`not_nonempty_gorensteinAlgebra_tripleCongruence`),
   and failure of $\varpi$-saturation when mod-$\varpi$ injectivity fails
   (`not_isTorsionFree_cokernel_uniformizerDegeneracyMap`).

## Canonical references

- K. A. Ribet (1990), *On modular representations of
  $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ arising from modular forms*, Invent. Math. 100,
  431–476 (§4–7).
- A. Wiles (1995), *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. 141,
  443–551 (Appendix).
- F. Diamond and J. Im (1995), *Modular forms and modular curves*, CMS Conf. Proc. 17, 39–133
  (§9–12).

## Main declarations

- **Ihara degeneracy duality**:
  `degeneracyDual`, `degeneracy_injective_iff_dual_surjective`,
  `surjective_degeneracyDual_id`, `not_surjective_degeneracyDual_zero`.
- **DVR $\varpi$-saturation and Ribet's congruence theorem**:
  `isTorsionFree_iff_uniformizer_smul_eq_zero`,
  `mod_uniformizer_injective_iff_quotient_torsionFree`,
  `mod_uniformizer_injective_iff_exists_isCompl`,
  `multiplicity_one_level_raising_congruence`,
  `gorenstein_level_raising_dvd_dualGen`.
- **Simultaneous $p$-adic Ribet witness**:
  `padic_ribet_congruence_witness`, `padic_ribet_dvd_dualGen_witness`,
  `padicThree_ribet_congruence_witness`.
- **Sharpness 1 (Rank-`3` non-Gorenstein triple congruence fiber product)**:
  `tripleCongruenceSubalgebra`, `tripleCongruenceBasis`, `tripleAugAnnihilatorEquiv`,
  `tripleSocle_linIndep`, `not_exists_cyclic_dual_generator_tripleCongruence`,
  `not_nonempty_gorensteinAlgebra_tripleCongruence`,
  `not_nonempty_gorensteinAlgebra_padicThree`.
- **Sharpness 2 (Failure of $\varpi$-saturation without mod-$\varpi$ injectivity)**:
  `uniformizerDegeneracyMap`, `bijective_uniformizerDegeneracyMap_one`,
  `injective_uniformizerDegeneracyMap`,
  `not_injective_mod_uniformizer_uniformizerDegeneracyMap`,
  `exists_nonzero_uniformizer_torsion_cokernel`,
  `not_isTorsionFree_cokernel_uniformizerDegeneracyMap`,
  `not_exists_isCompl_range_uniformizerDegeneracyMap`,
  `not_isTorsionFree_cokernel_padicThree`.
-/

@[expose] public section

open scoped Pointwise
open ModularityLifting.IharaCongruence.GorensteinAlgebra

namespace ModularityLifting.IharaCongruence.CongruenceModule

/-! ### 1. Ihara Vector-Space Degeneracy Duality -/

section VectorSpaceDuality

/-- The `k`-linear dual of a two-component degeneracy map `ι : M_old × M_old →ₗ[k] M_new`,
landing in `Module.Dual k M_old × Module.Dual k M_old`. -/
def degeneracyDual {k M_old M_new : Type*} [CommRing k]
    [AddCommGroup M_old] [Module k M_old] [AddCommGroup M_new] [Module k M_new]
    (ι : M_old × M_old →ₗ[k] M_new) :
    Module.Dual k M_new →ₗ[k] Module.Dual k M_old × Module.Dual k M_old :=
  LinearMap.prod
    ((LinearMap.inl k M_old M_old).dualMap ∘ₗ ι.dualMap)
    ((LinearMap.inr k M_old M_old).dualMap ∘ₗ ι.dualMap)

/-- First component of `degeneracyDual`. -/
@[simp]
theorem degeneracyDual_apply_fst {k M_old M_new : Type*} [CommRing k]
    [AddCommGroup M_old] [Module k M_old] [AddCommGroup M_new] [Module k M_new]
    (ι : M_old × M_old →ₗ[k] M_new) (φ : Module.Dual k M_new) (x : M_old) :
    (degeneracyDual ι φ).1 x = φ (ι (x, 0)) :=
  rfl

/-- Second component of `degeneracyDual`. -/
@[simp]
theorem degeneracyDual_apply_snd {k M_old M_new : Type*} [CommRing k]
    [AddCommGroup M_old] [Module k M_old] [AddCommGroup M_new] [Module k M_new]
    (ι : M_old × M_old →ₗ[k] M_new) (φ : Module.Dual k M_new) (y : M_old) :
    (degeneracyDual ι φ).2 y = φ (ι (0, y)) :=
  rfl

/-- **Ihara Injectivity $\iff$ Dual Surjectivity**: over a field `k`, a degeneracy map
`ι : M_old × M_old →ₗ[k] M_new` is injective if and only if its dual
`degeneracyDual ι : Dual k M_new →ₗ[k] Dual k M_old × Dual k M_old` is surjective. -/
theorem degeneracy_injective_iff_dual_surjective {k M_old M_new : Type*} [Field k]
    [AddCommGroup M_old] [Module k M_old] [AddCommGroup M_new] [Module k M_new]
    (ι : M_old × M_old →ₗ[k] M_new) :
    Function.Injective ι ↔ Function.Surjective (degeneracyDual ι) := by
  rw [← LinearMap.dualMap_surjective_iff]
  constructor
  · intro hsurj p
    obtain ⟨φ, hφ⟩ := hsurj (p.1.coprod p.2)
    refine ⟨φ, Prod.ext (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun y ↦ ?_)⟩
    · rw [degeneracyDual_apply_fst]
      have hx := LinearMap.congr_fun hφ (x, 0)
      simpa only [LinearMap.dualMap_apply, LinearMap.coprod_apply, map_zero, add_zero] using hx
    · rw [degeneracyDual_apply_snd]
      have hy := LinearMap.congr_fun hφ (0, y)
      simpa only [LinearMap.dualMap_apply, LinearMap.coprod_apply, map_zero, zero_add] using hy
  · intro hsurj θ
    obtain ⟨φ, hφ⟩ := hsurj (θ.comp (LinearMap.inl k M_old M_old),
      θ.comp (LinearMap.inr k M_old M_old))
    refine ⟨φ, LinearMap.ext fun xy ↦ ?_⟩
    rcases xy with ⟨x, y⟩
    have hxy : ((x : M_old), (y : M_old)) = (x, 0) + (0, y) := by
      ext
      · simp
      · simp
    have h1 := LinearMap.congr_fun (congrArg Prod.fst hφ) x
    have h2 := LinearMap.congr_fun (congrArg Prod.snd hφ) y
    change φ (ι (x, y)) = θ (x, y)
    rw [hxy, map_add, map_add, map_add, ← degeneracyDual_apply_fst, ← degeneracyDual_apply_snd,
      h1, h2]
    rfl

/-- Concrete positive witness: `degeneracyDual` of `LinearMap.id` on `k × k` is surjective. -/
theorem surjective_degeneracyDual_id (k : Type*) [Field k] :
    Function.Surjective (degeneracyDual (LinearMap.id : k × k →ₗ[k] k × k)) :=
  (degeneracy_injective_iff_dual_surjective (LinearMap.id : k × k →ₗ[k] k × k)).mp
    (fun _ _ h ↦ h)

/-- Concrete negative witness: `degeneracyDual` of `0 : k × k →ₗ[k] k` is not surjective. -/
theorem not_surjective_degeneracyDual_zero (k : Type*) [Field k] :
    ¬ Function.Surjective (degeneracyDual (0 : k × k →ₗ[k] k)) := by
  rw [← degeneracy_injective_iff_dual_surjective]
  intro hinj
  have h10 : ((1 : k), (0 : k)) = (0, 0) := hinj rfl
  exact one_ne_zero (congrArg Prod.fst h10)

end VectorSpaceDuality

/-! ### 2. DVR $\varpi$-Saturation, Direct-Summand Splitting, and Ribet's Congruence Theorem -/

private lemma mk_quotSMulTop_eq_zero_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) (x : M) :
    (Submodule.Quotient.mk x : QuotSMulTop r M) = 0 ↔ ∃ y : M, r • y = x := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  simp

private lemma pow_uniformizer_smul_eq_zero_imp {R Q : Type*} [CommRing R]
    [AddCommGroup Q] [Module R Q] {ϖ : R} (hreg : ∀ q : Q, ϖ • q = 0 → q = 0) :
    ∀ (n : ℕ) (q : Q), (ϖ ^ n) • q = 0 → q = 0
  | 0, q, hq => by
    rwa [pow_zero, one_smul] at hq
  | n + 1, q, hq => by
    rw [pow_succ', mul_smul] at hq
    exact pow_uniformizer_smul_eq_zero_imp hreg n q (hreg _ hq)

private lemma exists_pairing_notMem_span_uniformizer
    {O L : Type*} [CommRing O] [IsDomain O] [AddCommGroup L] [Module O L]
    {ϖ : O} (hϖ : Irreducible ϖ)
    {pairing : L →ₗ[O] L →ₗ[O] O} (hbij : Function.Bijective pairing)
    {w : L} (hw : (Submodule.Quotient.mk w : QuotSMulTop ϖ L) ≠ 0) :
    ∃ y : L, pairing w y ∉ Ideal.span {ϖ} := by
  by_contra h_no
  have h_all : ∀ y : L, ∃ c : O, pairing w y = ϖ * c := fun y ↦ by
    have hmem : pairing w y ∈ Ideal.span {ϖ} := by
      by_contra hy
      exact h_no ⟨y, hy⟩
    exact Ideal.mem_span_singleton.mp hmem
  let gFun : L → O := fun y ↦ Classical.choose (h_all y)
  have hgFun : ∀ y : L, ϖ * gFun y = pairing w y :=
    fun y ↦ (Classical.choose_spec (h_all y)).symm
  let g : Module.Dual O L :=
    { toFun := gFun
      map_add' := fun y₁ y₂ ↦ mul_left_cancel₀ hϖ.ne_zero (by
        rw [mul_add, hgFun, hgFun, hgFun, map_add])
      map_smul' := fun r y ↦ mul_left_cancel₀ hϖ.ne_zero (by
        rw [RingHom.id_apply, smul_eq_mul, mul_left_comm, hgFun, hgFun, map_smul, smul_eq_mul]) }
  obtain ⟨z, hz⟩ := hbij.surjective g
  have hwz : w = ϖ • z := by
    apply hbij.injective
    ext y
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hz]
    exact (hgFun y).symm
  exact hw ((mk_quotSMulTop_eq_zero_iff ϖ w).mpr ⟨z, hwz.symm⟩)

section DVRSaturationAndRibet

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- Over a DVR `O` with uniformizer `ϖ`, an `O`-module `Q` is `O`-torsion-free if and only if
multiplication by `ϖ` is injective on `Q`. -/
theorem isTorsionFree_iff_uniformizer_smul_eq_zero {Q : Type*} [AddCommGroup Q] [Module O Q]
    {ϖ : O} (hϖ : Irreducible ϖ) :
    Module.IsTorsionFree O Q ↔ ∀ q : Q, ϖ • q = 0 → q = 0 := by
  constructor
  · intro hTF q hq
    exact (smul_eq_zero.mp hq).resolve_left hϖ.ne_zero
  · intro hreg
    refine ⟨fun r hr q₁ q₂ hqq ↦ ?_⟩
    have hr0 : r ≠ 0 := hr.ne_zero
    have hqq' : r • q₁ = r • q₂ := hqq
    have hsub : r • (q₁ - q₂) = 0 := by
      rw [smul_sub, hqq', sub_self]
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hr0 hϖ
    have hpow : (ϖ ^ n) • (q₁ - q₂) = 0 := by
      rw [← hu, mul_comm, mul_smul, hsub, smul_zero]
    exact sub_eq_zero.mp (pow_uniformizer_smul_eq_zero_imp hreg n (q₁ - q₂) hpow)

/-- **Ribet's Saturation Criterion** (Ribet 1990, §5–6): for an injective `O`-linear degeneracy
embedding `α : L_old × L_old →ₗ[O] L_new` into a torsion-free `O`-module `L_new` over a DVR `O`
with uniformizer `ϖ`, the mod-`ϖ` reduction `QuotSMulTop.map ϖ α` is injective if and only if
the cokernel `L_new ⧸ LinearMap.range α` is `O`-torsion-free (equivalently `ϖ`-torsion-free). -/
theorem mod_uniformizer_injective_iff_quotient_torsionFree
    {L_old L_new : Type*} [AddCommGroup L_old] [Module O L_old]
    [AddCommGroup L_new] [Module O L_new] [Module.IsTorsionFree O L_new]
    {ϖ : O} (hϖ : Irreducible ϖ)
    {α : L_old × L_old →ₗ[O] L_new} (hα : Function.Injective α) :
    Function.Injective (QuotSMulTop.map ϖ α) ↔
      Module.IsTorsionFree O (L_new ⧸ LinearMap.range α) := by
  rw [isTorsionFree_iff_uniformizer_smul_eq_zero hϖ, ← LinearMap.ker_eq_bot, eq_bot_iff]
  constructor
  · intro hinj z hz
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    change Submodule.Quotient.mk (ϖ • y) = (0 : L_new ⧸ LinearMap.range α) at hz
    rw [Submodule.Quotient.mk_eq_zero] at hz ⊢
    obtain ⟨x, hx⟩ := hz
    have hx_ker : Submodule.Quotient.mk x ∈ LinearMap.ker (QuotSMulTop.map ϖ α) := by
      rw [LinearMap.mem_ker, QuotSMulTop.map_apply_mk, mk_quotSMulTop_eq_zero_iff]
      exact ⟨y, hx.symm⟩
    have hx0 : (Submodule.Quotient.mk x : QuotSMulTop ϖ (L_old × L_old)) = 0 := hinj hx_ker
    obtain ⟨x', rfl⟩ := (mk_quotSMulTop_eq_zero_iff ϖ x).mp hx0
    have hy : ϖ • (y - α x') = 0 := by
      rw [smul_sub, ← hx, map_smul, sub_self]
    have hy_eq : y = α x' := sub_eq_zero.mp ((smul_eq_zero.mp hy).resolve_left hϖ.ne_zero)
    exact ⟨x', hy_eq.symm⟩
  · intro htf q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, QuotSMulTop.map_apply_mk, mk_quotSMulTop_eq_zero_iff] at hq
    obtain ⟨y, hy⟩ := hq
    have hyQ : ϖ • (Submodule.Quotient.mk y : L_new ⧸ LinearMap.range α) = 0 := by
      change Submodule.Quotient.mk (ϖ • y) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨x, hy.symm⟩
    have hy0 := htf _ hyQ
    rw [Submodule.Quotient.mk_eq_zero] at hy0
    obtain ⟨x', rfl⟩ := hy0
    have hxx' : α x = α (ϖ • x') := by
      rw [map_smul, hy]
    rw [Submodule.mem_bot, hα hxx', mk_quotSMulTop_eq_zero_iff]
    exact ⟨x', rfl⟩

/-- **Direct-Summand Splitting Criterion**: when `L_new` is finite free over the DVR `O`, mod-`ϖ`
injectivity of `α : L_old × L_old →ₗ[O] L_new` holds if and only if `LinearMap.range α` has an
`O`-submodule complement `L_⊥` in `L_new`. -/
theorem mod_uniformizer_injective_iff_exists_isCompl
    {L_old L_new : Type*} [AddCommGroup L_old] [Module O L_old]
    [AddCommGroup L_new] [Module O L_new] [Module.Finite O L_new] [Module.Free O L_new]
    {ϖ : O} (hϖ : Irreducible ϖ)
    {α : L_old × L_old →ₗ[O] L_new} (hα : Function.Injective α) :
    Function.Injective (QuotSMulTop.map ϖ α) ↔
      ∃ L_perp : Submodule O L_new, IsCompl (LinearMap.range α) L_perp := by
  rw [mod_uniformizer_injective_iff_quotient_torsionFree hϖ hα]
  constructor
  · intro hTF
    have : Module.IsTorsionFree O (L_new ⧸ LinearMap.range α) := hTF
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (LinearMap.range α).mkQ LinearMap.id
      (Submodule.mkQ_surjective (LinearMap.range α))
    refine ⟨LinearMap.range s, IsCompl.of_eq ?_ ?_⟩
    · rw [eq_bot_iff]
      rintro z ⟨hz1, y, rfl⟩
      have hz_ker : s y ∈ LinearMap.ker (LinearMap.range α).mkQ := by
        rwa [Submodule.ker_mkQ]
      have hy0 : y = 0 := by
        calc
          y = LinearMap.id y := rfl
          _ = ((LinearMap.range α).mkQ ∘ₗ s) y := by rw [hs]
          _ = 0 := hz_ker
      rw [hy0, map_zero, Submodule.mem_bot]
    · rw [eq_top_iff]
      intro z _
      rw [Submodule.mem_sup]
      have hs_eq : (LinearMap.range α).mkQ (s ((LinearMap.range α).mkQ z)) =
          (LinearMap.range α).mkQ z :=
        LinearMap.congr_fun hs ((LinearMap.range α).mkQ z)
      have hmem_ker : z - s ((LinearMap.range α).mkQ z) ∈
          LinearMap.ker (LinearMap.range α).mkQ := by
        rw [LinearMap.mem_ker, map_sub, hs_eq, sub_self]
      rw [Submodule.ker_mkQ] at hmem_ker
      exact ⟨z - s ((LinearMap.range α).mkQ z), hmem_ker, s ((LinearMap.range α).mkQ z),
        ⟨(LinearMap.range α).mkQ z, rfl⟩, sub_add_cancel _ _⟩
  · rintro ⟨L_perp, hCompl⟩
    let e := Submodule.quotientEquivOfIsCompl (LinearMap.range α) L_perp hCompl
    refine ⟨fun r hr q₁ q₂ hqq ↦ e.injective ?_⟩
    have hsub : r • (e q₁ - e q₂) = 0 := by
      rw [smul_sub, ← map_smul, ← map_smul, sub_eq_zero]
      exact congrArg e hqq
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hr.ne_zero)

/-- **Ribet's Level-Raising / Level-Lowering Congruence Existence Theorem**
(Ribet 1990, §5–6, and Diamond–Im 1995, §9): suppose `S : SplitHeckePair O T O T_new` is a split
Hecke pair over a DVR `O` with uniformizer `ϖ`, `L_new` carries a `T`-module structure with a
perfect `T`-adjoint `O`-bilinear pairing, `α : L_old × L_old →ₗ[O] L_new` is injective mod `ϖ`,
`ker S.projRight` maps `L_new` into `LinearMap.range α`, and `v₀ : L_old × L_old` is mod-`ϖ`
nonzero with `α v₀` an `S.projLeft`-eigenvector pairing into `(ϖ)` against `im(α)`. When
`Ann_{T_new}(J_new) = ⊥`, Wiles's `etaIdeal` lies in `(ϖ)`, the congruence quotient is nontrivial,
`T_new ⧸ J_new` is nontrivial, and `T` does not split as `O × T_new`. -/
theorem multiplicity_one_level_raising_congruence
    {T T_new L_old L_new : Type*} [CommRing T] [CommRing T_new] [Algebra O T] [Algebra O T_new]
    [AddCommGroup L_old] [Module O L_old]
    [AddCommGroup L_new] [Module O L_new] [Module T L_new]
    {ϖ : O} (hϖ : Irreducible ϖ)
    (S : SplitHeckePair O T O T_new)
    (hAnn : (S.rightPureIdeal : Submodule T_new T_new).annihilator = ⊥)
    {pairing : L_new →ₗ[O] L_new →ₗ[O] O} (hbij : Function.Bijective pairing)
    (hadj : ∀ (t : T) (x y : L_new), pairing (t • x) y = pairing x (t • y))
    {α : L_old × L_old →ₗ[O] L_new} (h_ihara : Function.Injective (QuotSMulTop.map ϖ α))
    (h_new : ∀ (t : T) (y : L_new), S.projRight t = 0 → t • y ∈ LinearMap.range α)
    {v₀ : L_old × L_old} (hv₀ : (Submodule.Quotient.mk v₀ : QuotSMulTop ϖ (L_old × L_old)) ≠ 0)
    (heig : ∀ t : T, t • α v₀ = S.projLeft t • α v₀)
    (h_pair_old : ∀ x : L_old × L_old, pairing (α v₀) (α x) ∈ Ideal.span {ϖ}) :
    S.toAugmentedAlgebra.etaIdeal ≤ Ideal.span {ϖ} ∧
      Nontrivial S.toAugmentedAlgebra.CongruenceQuotient ∧
      Nontrivial (T_new ⧸ S.rightPureIdeal) ∧
      ¬ Function.Surjective S.prodHom := by
  have hw₀ : (Submodule.Quotient.mk (α v₀) : QuotSMulTop ϖ L_new) ≠ 0 := fun h0 ↦
    hv₀ (h_ihara (by rw [QuotSMulTop.map_apply_mk, h0, map_zero]))
  obtain ⟨y, hy⟩ := exists_pairing_notMem_span_uniformizer hϖ hbij hw₀
  have hy_unit : IsUnit (pairing (α v₀) y) := by
    rwa [← IsLocalRing.notMem_maximalIdeal, hϖ.maximalIdeal_eq]
  have hle : S.toAugmentedAlgebra.etaIdeal ≤ Ideal.span {ϖ} := by
    rw [← S.leftPureIdeal_eq_etaIdeal_of_annihilator_eq_bot hAnn]
    intro r hr
    rw [S.mem_leftPureIdeal_iff] at hr
    rcases hr with ⟨t, ht⟩
    have htL : S.projLeft t = r := congrArg Prod.fst ht
    have htR : S.projRight t = 0 := congrArg Prod.snd ht
    obtain ⟨x, hx⟩ := h_new t y htR
    have hprod_eq : r * pairing (α v₀) y = pairing (α v₀) (α x) := by
      calc
        r * pairing (α v₀) y = pairing (r • α v₀) y := by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        _ = pairing (t • α v₀) y := by rw [← htL, heig t]
        _ = pairing (α v₀) (t • y) := hadj t (α v₀) y
        _ = pairing (α v₀) (α x) := by rw [← hx]
    have hprod_mem : r * pairing (α v₀) y ∈ Ideal.span {ϖ} := by
      rw [hprod_eq]
      exact h_pair_old x
    rcases hy_unit with ⟨u, hu⟩
    have hr_eq : r = (r * pairing (α v₀) y) * (↑u⁻¹ : O) := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [hr_eq]
    exact (Ideal.span {ϖ}).mul_mem_right _ hprod_mem
  have hne_top : S.toAugmentedAlgebra.etaIdeal ≠ ⊤ := by
    intro htop
    rw [htop, top_le_iff, Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at hle
    exact hϖ.not_isUnit (isUnit_of_dvd_one hle)
  have hNontrivQ : Nontrivial S.toAugmentedAlgebra.CongruenceQuotient :=
    (S.toAugmentedAlgebra.nontrivial_congruenceQuotient_iff).mpr hne_top
  exact ⟨hle, hNontrivQ, (S.congruenceQuotientRingEquiv hAnn).symm.toEquiv.nontrivial,
    (S.etaIdeal_ne_top_iff_not_surjective_prodHom hAnn).mp hne_top⟩

/-- **Wiles–Gorenstein Numerical Divisibility Corollary**: when `T` in
`multiplicity_one_level_raising_congruence` is a symmetric Gorenstein `O`-algebra, the uniformizer
`ϖ` divides the Gorenstein dual invariant `S.projLeft (G.dualGen S.toAugmentedAlgebra)`. -/
theorem gorenstein_level_raising_dvd_dualGen
    {T T_new L_old L_new : Type*} [CommRing T] [CommRing T_new] [Algebra O T] [Algebra O T_new]
    [AddCommGroup L_old] [Module O L_old]
    [AddCommGroup L_new] [Module O L_new] [Module T L_new]
    {ϖ : O} (hϖ : Irreducible ϖ)
    (G : SymmetricGorensteinAlgebra O T)
    (S : SplitHeckePair O T O T_new)
    (hAnn : (S.rightPureIdeal : Submodule T_new T_new).annihilator = ⊥)
    {pairing : L_new →ₗ[O] L_new →ₗ[O] O} (hbij : Function.Bijective pairing)
    (hadj : ∀ (t : T) (x y : L_new), pairing (t • x) y = pairing x (t • y))
    {α : L_old × L_old →ₗ[O] L_new} (h_ihara : Function.Injective (QuotSMulTop.map ϖ α))
    (h_new : ∀ (t : T) (y : L_new), S.projRight t = 0 → t • y ∈ LinearMap.range α)
    {v₀ : L_old × L_old} (hv₀ : (Submodule.Quotient.mk v₀ : QuotSMulTop ϖ (L_old × L_old)) ≠ 0)
    (heig : ∀ t : T, t • α v₀ = S.projLeft t • α v₀)
    (h_pair_old : ∀ x : L_old × L_old, pairing (α v₀) (α x) ∈ Ideal.span {ϖ}) :
    ϖ ∣ S.projLeft (G.dualGen S.toAugmentedAlgebra) := by
  have hle := (multiplicity_one_level_raising_congruence hϖ S hAnn hbij hadj h_ihara h_new hv₀
    heig h_pair_old).1
  rw [G.gorenstein_dual_generator_eta, Ideal.span_le, Set.singleton_subset_iff,
    S.toAugmentedAlgebra_aug, SetLike.mem_coe, Ideal.mem_span_singleton] at hle
  exact hle

end DVRSaturationAndRibet

/-! ### 3. Simultaneous $p$-Adic Classical Witness on $\mathcal{O} = \mathbb{Z}_p$ -/

section PadicRibetWitness

private noncomputable def orthSumPairing {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : M →ₗ[R] M →ₗ[R] R) : (M × M) →ₗ[R] (M × M) →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y : M × M ↦ B x.1 y.1 + B x.2 y.2)
    (fun x₁ x₂ y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      abel)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun x y₁ y₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
      ring)

private lemma bijective_orthSumPairing {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {B : M →ₗ[R] M →ₗ[R] R} (hB : Function.Bijective B) :
    Function.Bijective (orthSumPairing B) := by
  constructor
  · intro x y hxy
    have h1 : B x.1 = B y.1 := by
      apply LinearMap.ext
      intro z
      have hz := LinearMap.congr_fun hxy (z, 0)
      simpa only [orthSumPairing, LinearMap.mk₂_apply, map_zero, add_zero] using hz
    have h2 : B x.2 = B y.2 := by
      apply LinearMap.ext
      intro z
      have hz := LinearMap.congr_fun hxy (0, z)
      simpa only [orthSumPairing, LinearMap.mk₂_apply, map_zero, zero_add] using hz
    exact Prod.ext (hB.injective h1) (hB.injective h2)
  · intro φ
    obtain ⟨x₁, hx₁⟩ := hB.surjective (φ.comp (LinearMap.inl R M M))
    obtain ⟨x₂, hx₂⟩ := hB.surjective (φ.comp (LinearMap.inr R M M))
    refine ⟨(x₁, x₂), ?_⟩
    apply LinearMap.ext
    rintro ⟨z₁, z₂⟩
    have hz : (z₁, z₂) = LinearMap.inl R M M z₁ + LinearMap.inr R M M z₂ := by
      ext
      · simp
      · simp
    conv_rhs => rw [hz, map_add]
    dsimp only [orthSumPairing, LinearMap.mk₂_apply]
    rw [LinearMap.congr_fun hx₁ z₁, LinearMap.congr_fun hx₂ z₂]
    rfl

/-- Concrete simultaneous witness over `O = ℤ_[p]` inhabiting all hypotheses of
`multiplicity_one_level_raising_congruence` on `L_old = ℤ_[p]` and `L_new = T_p × T_p`. -/
theorem padic_ribet_congruence_witness (p : ℕ) [Fact (Nat.Prime p)] :
    (congruenceHeckePair ℤ_[p] (p : ℤ_[p])).toAugmentedAlgebra.etaIdeal ≤
        Ideal.span {(p : ℤ_[p])} ∧
      Nontrivial (congruenceHeckePair ℤ_[p] (p : ℤ_[p])).toAugmentedAlgebra.CongruenceQuotient ∧
      Nontrivial (ℤ_[p] ⧸ (congruenceHeckePair ℤ_[p] (p : ℤ_[p])).rightPureIdeal) ∧
      ¬ Function.Surjective (congruenceHeckePair ℤ_[p] (p : ℤ_[p])).prodHom := by
  let ϖ : ℤ_[p] := (p : ℤ_[p])
  have hϖ : Irreducible ϖ := PadicInt.irreducible_p
  let Tp := congruenceSubalgebra ℤ_[p] ϖ
  let S := congruenceHeckePair ℤ_[p] ϖ
  let G := congruenceGorensteinAlgebra ℤ_[p] hϖ.ne_zero
  let e := congruenceLinearEquiv ℤ_[p] hϖ.ne_zero
  let e₂ : Tp := e (0, 1)
  have he₂_coe : (e₂ : ℤ_[p] × ℤ_[p]) = (ϖ, 0) := by
    change ((congruenceLinearEquiv ℤ_[p] hϖ.ne_zero (0, 1) : Tp) : ℤ_[p] × ℤ_[p]) = (ϖ, 0)
    rw [congruenceLinearEquiv_apply_coe]
    refine Prod.ext ?_ rfl
    ring
  have hAnn := annihilator_rightPureIdeal_congruenceHeckePair ℤ_[p] hϖ.ne_zero
  have hbij := bijective_orthSumPairing G.bijective_pairing
  have hadj : ∀ (t : Tp) (x y : Tp × Tp),
      orthSumPairing G.pairing (t • x) y = orthSumPairing G.pairing x (t • y) := by
    intro t x y
    dsimp only [orthSumPairing, LinearMap.mk₂_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [G.pairing_mul_left, G.pairing_mul_left]
  let α1 : ℤ_[p] →ₗ[ℤ_[p]] Tp := LinearMap.toSpanSingleton ℤ_[p] Tp e₂
  let r1 : Tp →ₗ[ℤ_[p]] ℤ_[p] := (LinearMap.snd ℤ_[p] ℤ_[p] ℤ_[p]).comp e.symm.toLinearMap
  let α : ℤ_[p] × ℤ_[p] →ₗ[ℤ_[p]] Tp × Tp := α1.prodMap α1
  let ret : Tp × Tp →ₗ[ℤ_[p]] ℤ_[p] × ℤ_[p] := r1.prodMap r1
  have hr1α1 : ∀ u : ℤ_[p], r1 (α1 u) = u := fun u ↦ by
    change (e.symm (u • e (0, 1))).2 = u
    rw [map_smul, LinearEquiv.symm_apply_apply]
    simp
  have hret : ret ∘ₗ α = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨u, v⟩
    exact Prod.ext (hr1α1 u) (hr1α1 v)
  have h_ihara : Function.Injective (QuotSMulTop.map ϖ α) := by
    intro q₁ q₂ hq
    have hcomp := congrArg (QuotSMulTop.map ϖ ret) hq
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← QuotSMulTop.map_comp, hret,
      QuotSMulTop.map_id, LinearMap.id_apply, LinearMap.id_apply] at hcomp
  have h_new : ∀ (t : Tp) (y : Tp × Tp), S.projRight t = 0 → t • y ∈ LinearMap.range α := by
    intro t y htR
    have ht2 : t.1.2 = 0 := by
      simpa only [S, congruenceHeckePair_projRight] using htR
    obtain ⟨u, hu⟩ := (mem_congruenceSubalgebra_iff t.1).mp t.2
    rw [ht2, sub_zero] at hu
    refine ⟨(u * y.1.1.1, u * y.2.1.1), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change (u * y.1.1.1) • (e₂ : ℤ_[p] × ℤ_[p]) = (t : ℤ_[p] × ℤ_[p]) * (y.1 : ℤ_[p] × ℤ_[p])
      rw [he₂_coe]
      refine Prod.ext ?_ ?_
      · change (u * y.1.1.1) * ϖ = t.1.1 * y.1.1.1
        rw [hu]
        ring
      · change (u * y.1.1.1) * 0 = t.1.2 * y.1.1.2
        rw [ht2, mul_zero, zero_mul]
    · change (u * y.2.1.1) • (e₂ : ℤ_[p] × ℤ_[p]) = (t : ℤ_[p] × ℤ_[p]) * (y.2 : ℤ_[p] × ℤ_[p])
      rw [he₂_coe]
      refine Prod.ext ?_ ?_
      · change (u * y.2.1.1) * ϖ = t.1.1 * y.2.1.1
        rw [hu]
        ring
      · change (u * y.2.1.1) * 0 = t.1.2 * y.2.1.2
        rw [ht2, mul_zero, zero_mul]
  have hv₀ : (Submodule.Quotient.mk ((1 : ℤ_[p]), (0 : ℤ_[p])) :
      QuotSMulTop ϖ (ℤ_[p] × ℤ_[p])) ≠ 0 := by
    intro h0
    obtain ⟨⟨a, _⟩, ha⟩ := (mk_quotSMulTop_eq_zero_iff ϖ ((1 : ℤ_[p]), (0 : ℤ_[p]))).mp h0
    have ha1 : ϖ * a = 1 := congrArg Prod.fst ha
    exact hϖ.not_isUnit (isUnit_of_dvd_one ⟨a, ha1.symm⟩)
  have heig : ∀ t : Tp, t • α (1, 0) = S.projLeft t • α (1, 0) := by
    intro t
    have hproj : S.projLeft t = t.1.1 := congruenceHeckePair_projLeft t
    rw [hproj]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (t : ℤ_[p] × ℤ_[p]) * ((1 : ℤ_[p]) • (e₂ : ℤ_[p] × ℤ_[p])) =
        t.1.1 • ((1 : ℤ_[p]) • (e₂ : ℤ_[p] × ℤ_[p]))
      rw [one_smul, he₂_coe]
      refine Prod.ext rfl ?_
      change t.1.2 * 0 = t.1.1 * 0
      rw [mul_zero, mul_zero]
    · change (t : ℤ_[p] × ℤ_[p]) * ((0 : ℤ_[p]) • (e₂ : ℤ_[p] × ℤ_[p])) =
        t.1.1 • ((0 : ℤ_[p]) • (e₂ : ℤ_[p] × ℤ_[p]))
      rw [zero_smul, mul_zero, smul_zero]
  have h_pair_old : ∀ x : ℤ_[p] × ℤ_[p],
      orthSumPairing G.pairing (α (1, 0)) (α x) ∈ Ideal.span {ϖ} := by
    intro x
    have he₂_eq : e₂ = G.dualGen (congruenceAugmentedAlgebra ℤ_[p] ϖ) := by
      rw [dualGen_congruenceGorensteinAlgebra ℤ_[p] hϖ.ne_zero]
      exact Subtype.ext he₂_coe
    have hval : orthSumPairing G.pairing (α (1, 0)) (α x) = ϖ * x.1 := by
      change G.pairing ((1 : ℤ_[p]) • e₂) (x.1 • e₂) + G.pairing ((0 : ℤ_[p]) • e₂) (x.2 • e₂) =
        ϖ * x.1
      rw [one_smul, zero_smul, map_zero, LinearMap.zero_apply, add_zero, map_smul, smul_eq_mul,
        he₂_eq, G.pairing_dualGen, congruenceAugmentedAlgebra_aug, ← he₂_eq, he₂_coe]
      ring
    rw [hval, Ideal.mem_span_singleton]
    exact dvd_mul_right ϖ x.1
  exact multiplicity_one_level_raising_congruence hϖ S hAnn hbij hadj h_ihara h_new hv₀ heig
    h_pair_old

/-- Concrete $p$-adic witness for Wiles–Gorenstein numerical divisibility `p ∣ π(t_π)`. -/
theorem padic_ribet_dvd_dualGen_witness (p : ℕ) [Fact (Nat.Prime p)] :
    (p : ℤ_[p]) ∣ (congruenceHeckePair ℤ_[p] (p : ℤ_[p])).projLeft
      ((congruenceGorensteinAlgebra ℤ_[p] (PadicInt.irreducible_p (p := p)).ne_zero).dualGen
        (congruenceHeckePair ℤ_[p] (p : ℤ_[p])).toAugmentedAlgebra) := by
  rw [congruenceHeckePair_toAugmentedAlgebra,
    dualGen_congruenceGorensteinAlgebra ℤ_[p] (PadicInt.irreducible_p (p := p)).ne_zero,
    congruenceHeckePair_projLeft]

/-- Unconditional concrete specialization of `padic_ribet_congruence_witness` at `p = 3`. -/
theorem padicThree_ribet_congruence_witness :
    Nontrivial (congruenceHeckePair ℤ_[3] (3 : ℤ_[3])).toAugmentedAlgebra.CongruenceQuotient ∧
      ¬ Function.Surjective (congruenceHeckePair ℤ_[3] (3 : ℤ_[3])).prodHom := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := padic_ribet_congruence_witness 3
  exact ⟨h.2.1, h.2.2.2⟩

end PadicRibetWitness

/-! ### 4. Sharpness 1: Rank-`3` Non-Gorenstein Triple Congruence Fiber Product -/

section NonGorensteinSharpness

/-- The rank-`3` triple congruence fiber-product `O`-subalgebra
`T_nonGor = {(a, b, c) ∈ O × O × O | r ∣ b - a ∧ r ∣ c - a}` (isomorphic mod `ϖ` to
`k[x, y] / (x², x y, y²)`), providing the canonical counterexample to Gorenstein self-duality and
multiplicity one when three components meet modulo `ϖ` (Ribet 1990, §6, and Diamond–Im 1995,
§11). -/
def tripleCongruenceSubalgebra (O : Type*) [CommRing O] (r : O) :
    Subalgebra O (O × O × O) where
  carrier := {x : O × O × O | r ∣ x.2.1 - x.1 ∧ r ∣ x.2.2 - x.1}
  mul_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩
    · change r ∣ x.2.1 * y.2.1 - x.1 * y.1
      have h1 : x.2.1 * y.2.1 - x.1 * y.1 = (x.2.1 - x.1) * y.2.1 + x.1 * (y.2.1 - y.1) := by
        ring
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_left hx1 y.2.1) (dvd_mul_of_dvd_right hy1 x.1)
    · change r ∣ x.2.2 * y.2.2 - x.1 * y.1
      have h2 : x.2.2 * y.2.2 - x.1 * y.1 = (x.2.2 - x.1) * y.2.2 + x.1 * (y.2.2 - y.1) := by
        ring
      rw [h2]
      exact dvd_add (dvd_mul_of_dvd_left hx2 y.2.2) (dvd_mul_of_dvd_right hy2 x.1)
  one_mem' := ⟨by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩
    · change r ∣ (x.2.1 + y.2.1) - (x.1 + y.1)
      have h1 : (x.2.1 + y.2.1) - (x.1 + y.1) = (x.2.1 - x.1) + (y.2.1 - y.1) := by abel
      rw [h1]
      exact dvd_add hx1 hy1
    · change r ∣ (x.2.2 + y.2.2) - (x.1 + y.1)
      have h2 : (x.2.2 + y.2.2) - (x.1 + y.1) = (x.2.2 - x.1) + (y.2.2 - y.1) := by abel
      rw [h2]
      exact dvd_add hx2 hy2
  zero_mem' := ⟨by simp, by simp⟩
  algebraMap_mem' c := ⟨by simp, by simp⟩

/-- At unit modulus `r = 1`, `tripleCongruenceSubalgebra O 1` equals `⊤` inside `O × O × O`. -/
@[simp]
theorem tripleCongruenceSubalgebra_one (O : Type*) [CommRing O] :
    tripleCongruenceSubalgebra O (1 : O) = ⊤ := by
  ext x
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨one_dvd _, one_dvd _⟩⟩

/-- First-coordinate augmentation `(a, b, c) ↦ a` on `tripleCongruenceSubalgebra O r`. -/
def tripleAugmentedAlgebra (O : Type*) [CommRing O] (r : O) :
    AugmentedAlgebra O (tripleCongruenceSubalgebra O r) :=
  ⟨(AlgHom.fst O O (O × O)).comp (tripleCongruenceSubalgebra O r).val⟩

/-- Evaluation of `tripleAugmentedAlgebra`. -/
@[simp]
theorem tripleAugmentedAlgebra_aug {O : Type*} [CommRing O] {r : O}
    (x : tripleCongruenceSubalgebra O r) :
    (tripleAugmentedAlgebra O r).aug x = x.1.1 :=
  rfl

/-- At `r = 1`, `etaIdeal` of `tripleAugmentedAlgebra O 1` is `⊤`. -/
@[simp]
theorem etaIdeal_tripleAugmentedAlgebra_one (O : Type*) [CommRing O] :
    (tripleAugmentedAlgebra O (1 : O)).etaIdeal = ⊤ := by
  rw [AugmentedAlgebra.etaIdeal_eq_top_iff]
  refine ⟨⟨(1, 0, 0), ⟨one_dvd _, one_dvd _⟩⟩, ?_, rfl⟩
  rw [AugmentedAlgebra.mem_augAnnihilator_iff]
  intro x hx
  have hx0 : x.1.1 = 0 := by
    simpa only [AugmentedAlgebra.mem_augIdeal_iff, tripleAugmentedAlgebra_aug] using hx
  refine Subtype.ext (Prod.ext ?_ (Prod.ext (zero_mul _) (zero_mul _)))
  change 1 * x.1.1 = 0
  rw [one_mul, hx0]

/-- Explicit `O`-linear equivalence `(Fin 3 → O) ≃ₗ[O] tripleCongruenceSubalgebra O r` sending
`(a, u, v) ↦ (a, a + r * u, a + r * v)` over an integral domain `O` with `r ≠ 0`. -/
noncomputable def tripleCongruenceLinearEquiv (O : Type*) [CommRing O] [IsDomain O]
    {r : O} (hr : r ≠ 0) :
    (Fin 3 → O) ≃ₗ[O] tripleCongruenceSubalgebra O r :=
  LinearEquiv.ofBijective
    ({ toFun := fun f ↦ ⟨(f 0, f 0 + r * f 1, f 0 + r * f 2), ⟨⟨f 1, by ring⟩, ⟨f 2, by ring⟩⟩⟩
       map_add' := fun f g ↦ by
         refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
         · dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Subalgebra.coe_add]
           ring
         · dsimp only [Pi.add_apply, Prod.snd_add, Subalgebra.coe_add]
           ring
       map_smul' := fun c f ↦ by
         refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
         · dsimp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_eq_mul,
             RingHom.id_apply]
           ring
         · dsimp only [Pi.smul_apply, Prod.smul_snd, SetLike.val_smul, smul_eq_mul,
             RingHom.id_apply]
           ring } : (Fin 3 → O) →ₗ[O] tripleCongruenceSubalgebra O r)
    ⟨fun f g hfg ↦ by
      have h0 : f 0 = g 0 :=
        congrArg (fun z : tripleCongruenceSubalgebra O r ↦ z.1.1) hfg
      have h1 : f 0 + r * f 1 = g 0 + r * g 1 :=
        congrArg (fun z : tripleCongruenceSubalgebra O r ↦ z.1.2.1) hfg
      have h2 : f 0 + r * f 2 = g 0 + r * g 2 :=
        congrArg (fun z : tripleCongruenceSubalgebra O r ↦ z.1.2.2) hfg
      funext i
      fin_cases i
      · exact h0
      · change f 1 = g 1
        exact mul_left_cancel₀ hr (by linear_combination h1 - h0)
      · change f 2 = g 2
        exact mul_left_cancel₀ hr (by linear_combination h2 - h0),
    fun x ↦ by
      obtain ⟨u, hu⟩ := x.2.1
      obtain ⟨v, hv⟩ := x.2.2
      refine ⟨fun i ↦ if i = 0 then x.1.1 else if i = 1 then u else v,
        Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))⟩
      · change x.1.1 + r * (if (1 : Fin 3) = 0 then x.1.1 else if (1 : Fin 3) = 1 then u else v) =
          x.1.2.1
        have h10 : ¬ ((1 : Fin 3) = 0) := by decide
        simp only [h10, ↓reduceIte]
        linear_combination -hu
      · change x.1.1 + r * (if (2 : Fin 3) = 0 then x.1.1 else if (2 : Fin 3) = 1 then u else v) =
          x.1.2.2
        have h20 : ¬ ((2 : Fin 3) = 0) := by decide
        have h21 : ¬ ((2 : Fin 3) = 1) := by decide
        simp only [h20, h21, ↓reduceIte]
        linear_combination -hv⟩

/-- Underlying triple of `tripleCongruenceLinearEquiv O hr f`. -/
@[simp]
theorem tripleCongruenceLinearEquiv_apply_coe {O : Type*} [CommRing O] [IsDomain O]
    {r : O} (hr : r ≠ 0) (f : Fin 3 → O) :
    ((tripleCongruenceLinearEquiv O hr f : tripleCongruenceSubalgebra O r) : O × O × O) =
      (f 0, f 0 + r * f 1, f 0 + r * f 2) :=
  rfl

/-- Explicit rank-`3` `O`-basis `(1, 1, 1)`, `(0, r, 0)`, `(0, 0, r)` of
`tripleCongruenceSubalgebra O r`. -/
noncomputable def tripleCongruenceBasis (O : Type*) [CommRing O] [IsDomain O]
    {r : O} (hr : r ≠ 0) :
    Module.Basis (Fin 3) O (tripleCongruenceSubalgebra O r) :=
  (Pi.basisFun O (Fin 3)).map (tripleCongruenceLinearEquiv O hr)

/-- Even though `tripleCongruenceSubalgebra O r` is non-Gorenstein, the annihilator
`Ann(ker π₁) = {(r w, 0, 0)}` of its first projection has rank `1` over `O`. -/
noncomputable def tripleAugAnnihilatorEquiv (O : Type*) [CommRing O] [IsDomain O]
    {r : O} (hr : r ≠ 0) :
    O ≃ₗ[O] ((tripleAugmentedAlgebra O r).augAnnihilator.restrictScalars O) :=
  LinearEquiv.ofBijective
    ({ toFun := fun w ↦
         ⟨⟨(r * w, 0, 0), ⟨⟨-w, by ring⟩, ⟨-w, by ring⟩⟩⟩, by
           change ⟨(r * w, 0, 0), _⟩ ∈ (tripleAugmentedAlgebra O r).augAnnihilator
           rw [AugmentedAlgebra.mem_augAnnihilator_iff]
           intro x hx
           have hx1 : x.1.1 = 0 := by
             simpa only [AugmentedAlgebra.mem_augIdeal_iff, tripleAugmentedAlgebra_aug] using hx
           refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
           · change (r * w) * x.1.1 = 0
             rw [hx1, mul_zero]
           · exact zero_mul x.1.2.1
           · exact zero_mul x.1.2.2⟩
       map_add' := fun w₁ w₂ ↦ by
         refine Subtype.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
         · change r * (w₁ + w₂) = r * w₁ + r * w₂
           ring
         · exact (add_zero 0).symm
         · exact (add_zero 0).symm
       map_smul' := fun c w ↦ by
         refine Subtype.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
         · change r * (c * w) = c * (r * w)
           ring
         · exact (mul_zero c).symm
         · exact (mul_zero c).symm } :
      O →ₗ[O] ((tripleAugmentedAlgebra O r).augAnnihilator.restrictScalars O))
    ⟨fun w₁ w₂ hw ↦ mul_left_cancel₀ hr
      (congrArg (fun z : ((tripleAugmentedAlgebra O r).augAnnihilator.restrictScalars O) ↦
        z.1.1.1) hw),
    fun z ↦ by
      have hz_ann := (AugmentedAlgebra.mem_augAnnihilator_iff _).mp z.2
      have he₁_mem : (⟨(0, r, 0), ⟨⟨1, by ring⟩, ⟨0, by ring⟩⟩⟩ :
          tripleCongruenceSubalgebra O r) ∈ (tripleAugmentedAlgebra O r).augIdeal := by
        rw [AugmentedAlgebra.mem_augIdeal_iff, tripleAugmentedAlgebra_aug]
      have he₂_mem : (⟨(0, 0, r), ⟨⟨0, by ring⟩, ⟨1, by ring⟩⟩⟩ :
          tripleCongruenceSubalgebra O r) ∈ (tripleAugmentedAlgebra O r).augIdeal := by
        rw [AugmentedAlgebra.mem_augIdeal_iff, tripleAugmentedAlgebra_aug]
      have hz2_mul : z.1.1.2.1 * r = 0 :=
        congrArg (fun u : tripleCongruenceSubalgebra O r ↦ u.1.2.1) (hz_ann _ he₁_mem)
      have hz3_mul : z.1.1.2.2 * r = 0 :=
        congrArg (fun u : tripleCongruenceSubalgebra O r ↦ u.1.2.2) (hz_ann _ he₂_mem)
      have hz2 : z.1.1.2.1 = 0 := (mul_eq_zero.mp hz2_mul).resolve_right hr
      have hz3 : z.1.1.2.2 = 0 := (mul_eq_zero.mp hz3_mul).resolve_right hr
      obtain ⟨u, hu⟩ := z.1.2.1
      rw [hz2, zero_sub] at hu
      refine ⟨-u, Subtype.ext (Subtype.ext (Prod.ext ?_ (Prod.ext hz2.symm hz3.symm)))⟩
      change r * -u = z.1.1.1
      linear_combination hu⟩

/-- **Rank-`2` Mod-`ϖ` Socle**: in `tripleCongruenceSubalgebra O ϖ` modulo `ϖ`, the two basis
elements `e₁ = (0, ϖ, 0)` and `e₂ = (0, 0, ϖ)` are both annihilated mod `ϖ` by `ker π₁` and are
`O ⧸ (ϖ)`-linearly independent (`c₁ • ē₁ + c₂ • ē₂ = 0 → c₁, c₂ ∈ (ϖ)`). -/
theorem tripleSocle_linIndep {O : Type*} [CommRing O] [IsDomain O]
    {ϖ : O} (hϖ : ϖ ≠ 0) :
    let e₁ : tripleCongruenceSubalgebra O ϖ := ⟨(0, ϖ, 0), ⟨⟨1, by ring⟩, ⟨0, by ring⟩⟩⟩
    let e₂ : tripleCongruenceSubalgebra O ϖ := ⟨(0, 0, ϖ), ⟨⟨0, by ring⟩, ⟨1, by ring⟩⟩⟩
    (∀ x ∈ (tripleAugmentedAlgebra O ϖ).augIdeal,
      (Submodule.Quotient.mk (x * e₁) : QuotSMulTop ϖ (tripleCongruenceSubalgebra O ϖ)) = 0 ∧
      (Submodule.Quotient.mk (x * e₂) : QuotSMulTop ϖ (tripleCongruenceSubalgebra O ϖ)) = 0) ∧
    (∀ c₁ c₂ : O,
      (Submodule.Quotient.mk (c₁ • e₁ + c₂ • e₂) :
          QuotSMulTop ϖ (tripleCongruenceSubalgebra O ϖ)) = 0 →
        c₁ ∈ Ideal.span {ϖ} ∧ c₂ ∈ Ideal.span {ϖ}) := by
  intro e₁ e₂
  constructor
  · intro x hx
    have hx1 : x.1.1 = 0 := by
      simpa only [AugmentedAlgebra.mem_augIdeal_iff, tripleAugmentedAlgebra_aug] using hx
    obtain ⟨u, hu⟩ := x.2.1
    obtain ⟨v, hv⟩ := x.2.2
    rw [hx1, sub_zero] at hu hv
    constructor
    · rw [mk_quotSMulTop_eq_zero_iff]
      refine ⟨u • e₁, Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
      · change ϖ * (u * 0) = x.1.1 * 0
        ring
      · change ϖ * (u * ϖ) = x.1.2.1 * ϖ
        rw [hu]
        ring
      · change ϖ * (u * 0) = x.1.2.2 * 0
        ring
    · rw [mk_quotSMulTop_eq_zero_iff]
      refine ⟨v • e₂, Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
      · change ϖ * (v * 0) = x.1.1 * 0
        ring
      · change ϖ * (v * 0) = x.1.2.1 * 0
        ring
      · change ϖ * (v * ϖ) = x.1.2.2 * ϖ
        rw [hv]
        ring
  · intro c₁ c₂ hc
    obtain ⟨y, hy⟩ := (mk_quotSMulTop_eq_zero_iff ϖ (c₁ • e₁ + c₂ • e₂)).mp hc
    have hy1 : ϖ * y.1.1 = 0 := by
      simpa [e₁, e₂] using congrArg (fun z : tripleCongruenceSubalgebra O ϖ ↦ z.1.1) hy
    have hy1_zero : y.1.1 = 0 := (mul_eq_zero.mp hy1).resolve_left hϖ
    obtain ⟨u, hu⟩ := y.2.1
    obtain ⟨v, hv⟩ := y.2.2
    rw [hy1_zero, sub_zero] at hu hv
    have hy2 : ϖ * y.1.2.1 = c₁ * ϖ := by
      simpa [e₁, e₂] using congrArg (fun z : tripleCongruenceSubalgebra O ϖ ↦ z.1.2.1) hy
    have hy3 : ϖ * y.1.2.2 = c₂ * ϖ := by
      simpa [e₁, e₂] using congrArg (fun z : tripleCongruenceSubalgebra O ϖ ↦ z.1.2.2) hy
    rw [hu] at hy2
    rw [hv] at hy3
    have hc1 : c₁ = ϖ * u := mul_right_cancel₀ hϖ (by linear_combination -hy2)
    have hc2 : c₂ = ϖ * v := mul_right_cancel₀ hϖ (by linear_combination -hy3)
    exact ⟨Ideal.mem_span_singleton.mpr ⟨u, hc1⟩, Ideal.mem_span_singleton.mpr ⟨v, hc2⟩⟩

/-- **Failure of Multiplicity One on `Hom_O(T_nonGor, O)`**: over a DVR `O` with uniformizer `ϖ`,
`Module.Dual O (tripleCongruenceSubalgebra O ϖ)` is not cyclic over
`tripleCongruenceSubalgebra O ϖ`. -/
theorem not_exists_cyclic_dual_generator_tripleCongruence
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) :
    ¬ ∃ φ : Module.Dual O (tripleCongruenceSubalgebra O ϖ),
      ∀ ψ : Module.Dual O (tripleCongruenceSubalgebra O ϖ),
        ∃ t : tripleCongruenceSubalgebra O ϖ,
          ∀ x : tripleCongruenceSubalgebra O ϖ, ψ x = φ (t * x) := by
  rintro ⟨φ, hφ⟩
  let e := tripleCongruenceLinearEquiv O hϖ.ne_zero
  let f₁ : Fin 3 → O := fun i ↦ if i = 1 then 1 else 0
  let f₂ : Fin 3 → O := fun i ↦ if i = 2 then 1 else 0
  let e₁ : tripleCongruenceSubalgebra O ϖ := e f₁
  let e₂ : tripleCongruenceSubalgebra O ϖ := e f₂
  let δ₁ : Module.Dual O (tripleCongruenceSubalgebra O ϖ) :=
    (LinearMap.proj (1 : Fin 3)).comp e.symm.toLinearMap
  let δ₂ : Module.Dual O (tripleCongruenceSubalgebra O ϖ) :=
    (LinearMap.proj (2 : Fin 3)).comp e.symm.toLinearMap
  obtain ⟨t, ht⟩ := hφ δ₁
  obtain ⟨t', ht'⟩ := hφ δ₂
  have he1_coe : (e₁ : O × O × O) = (0, ϖ, 0) := by
    change ((tripleCongruenceLinearEquiv O hϖ.ne_zero f₁ : tripleCongruenceSubalgebra O ϖ) :
      O × O × O) = (0, ϖ, 0)
    rw [tripleCongruenceLinearEquiv_apply_coe]
    simp [f₁]
  have he2_coe : (e₂ : O × O × O) = (0, 0, ϖ) := by
    change ((tripleCongruenceLinearEquiv O hϖ.ne_zero f₂ : tripleCongruenceSubalgebra O ϖ) :
      O × O × O) = (0, 0, ϖ)
    rw [tripleCongruenceLinearEquiv_apply_coe]
    simp [f₂]
  have hte1 : t * e₁ = t.1.2.1 • e₁ := by
    apply Subtype.ext
    change (t : O × O × O) * (e₁ : O × O × O) = t.1.2.1 • (e₁ : O × O × O)
    rw [he1_coe]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · change t.1.1 * 0 = t.1.2.1 * 0
      rw [mul_zero, mul_zero]
    · change t.1.2.2 * 0 = t.1.2.1 * 0
      rw [mul_zero, mul_zero]
  have hte2 : t * e₂ = t.1.2.2 • e₂ := by
    apply Subtype.ext
    change (t : O × O × O) * (e₂ : O × O × O) = t.1.2.2 • (e₂ : O × O × O)
    rw [he2_coe]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change t.1.1 * 0 = t.1.2.2 * 0
      rw [mul_zero, mul_zero]
    · change t.1.2.1 * 0 = t.1.2.2 * 0
      rw [mul_zero, mul_zero]
  have ht'e2 : t' * e₂ = t'.1.2.2 • e₂ := by
    apply Subtype.ext
    change (t' : O × O × O) * (e₂ : O × O × O) = t'.1.2.2 • (e₂ : O × O × O)
    rw [he2_coe]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change t'.1.1 * 0 = t'.1.2.2 * 0
      rw [mul_zero, mul_zero]
    · change t'.1.2.1 * 0 = t'.1.2.2 * 0
      rw [mul_zero, mul_zero]
  have hδ1_e1 : δ₁ e₁ = 1 := by simp [δ₁, e₁, f₁]
  have hδ1_e2 : δ₁ e₂ = 0 := by simp [δ₁, e₂, f₂]
  have hδ2_e2 : δ₂ e₂ = 1 := by simp [δ₂, e₂, f₂]
  have h1 : t.1.2.1 * φ e₁ = 1 := by
    have h := ht e₁
    rwa [hδ1_e1, hte1, map_smul, smul_eq_mul, eq_comm] at h
  have ht21_unit : IsUnit t.1.2.1 := isUnit_of_dvd_one ⟨φ e₁, h1.symm⟩
  have ht22_unit : IsUnit t.1.2.2 := by
    rw [← IsLocalRing.notMem_maximalIdeal, hϖ.maximalIdeal_eq]
    intro hmem
    obtain ⟨u, hu⟩ := t.2.1
    obtain ⟨v, hv⟩ := t.2.2
    have hdiff : t.1.2.1 = t.1.2.2 + ϖ * (u - v) := by
      linear_combination hu - hv
    have hmem21 : t.1.2.1 ∈ Ideal.span {ϖ} := by
      rw [hdiff]
      exact (Ideal.span {ϖ}).add_mem hmem (Ideal.mem_span_singleton.mpr ⟨u - v, rfl⟩)
    rw [← hϖ.maximalIdeal_eq, IsLocalRing.mem_maximalIdeal] at hmem21
    exact hmem21 ht21_unit
  have h0 : t.1.2.2 * φ e₂ = 0 := by
    have h := ht e₂
    rwa [hδ1_e2, hte2, map_smul, smul_eq_mul, eq_comm] at h
  have hφe2 : φ e₂ = 0 := (mul_eq_zero.mp h0).resolve_left ht22_unit.ne_zero
  have hbad : (1 : O) = 0 := by
    have h := ht' e₂
    rwa [hδ2_e2, ht'e2, map_smul, smul_eq_mul, hφe2, mul_zero] at h
  exact one_ne_zero hbad

/-- **Sharpness Theorem 1 (Non-Gorensteinness of `tripleCongruenceSubalgebra`)**: over any DVR `O`
with uniformizer `ϖ`, the rank-`3` triple fiber-product algebra `tripleCongruenceSubalgebra O ϖ`
admits no symmetric Gorenstein `O`-algebra structure. -/
theorem not_nonempty_gorensteinAlgebra_tripleCongruence
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) :
    ¬ Nonempty (SymmetricGorensteinAlgebra O (tripleCongruenceSubalgebra O ϖ)) := by
  rintro ⟨G⟩
  exact not_exists_cyclic_dual_generator_tripleCongruence hϖ G.exists_cyclic_dual_generator

/-- Unconditional concrete specialization on `O = ℤ_[3]`, `ϖ = 3`. -/
theorem not_nonempty_gorensteinAlgebra_padicThree :
    ¬ Nonempty (SymmetricGorensteinAlgebra ℤ_[3]
        (tripleCongruenceSubalgebra ℤ_[3] (3 : ℤ_[3]))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact not_nonempty_gorensteinAlgebra_tripleCongruence PadicInt.irreducible_p

end NonGorensteinSharpness

/-! ### 5. Sharpness 2: Failure of $\varpi$-Saturation Without Mod-$\varpi$ Injectivity -/

section NonSaturatedSharpness

/-- Degeneracy-style rank-`2` scalar map `(x, y) ↦ (ϖ • x, ϖ • y) : O × O →ₗ[O] O × O` whose
generic fiber is an isomorphism when `ϖ ≠ 0`, while its mod-`ϖ` reduction vanishes for nonunit
`ϖ`. -/
def uniformizerDegeneracyMap (O : Type*) [CommRing O] (ϖ : O) :
    O × O →ₗ[O] O × O :=
  ϖ • LinearMap.id

/-- Evaluation of `uniformizerDegeneracyMap`. -/
@[simp]
theorem uniformizerDegeneracyMap_apply {O : Type*} [CommRing O] (ϖ : O) (p : O × O) :
    uniformizerDegeneracyMap O ϖ p = ϖ • p :=
  rfl

/-- At unit scalar `ϖ = 1`, `uniformizerDegeneracyMap O 1` is bijective (positive witness). -/
theorem bijective_uniformizerDegeneracyMap_one (O : Type*) [CommRing O] :
    Function.Bijective (uniformizerDegeneracyMap O (1 : O)) := by
  change Function.Bijective ((1 : O) • (LinearMap.id : O × O →ₗ[O] O × O))
  rw [one_smul]
  exact Function.bijective_id

/-- `uniformizerDegeneracyMap O ϖ` is injective over any integral domain `O` when `ϖ ≠ 0`. -/
theorem injective_uniformizerDegeneracyMap {O : Type*} [CommRing O] [IsDomain O]
    {ϖ : O} (hϖ : ϖ ≠ 0) :
    Function.Injective (uniformizerDegeneracyMap O ϖ) := by
  intro x y hxy
  exact Prod.ext (mul_left_cancel₀ hϖ (congrArg Prod.fst hxy))
    (mul_left_cancel₀ hϖ (congrArg Prod.snd hxy))

/-- Over any commutative ring `O` with irreducible element `ϖ`, `uniformizerDegeneracyMap O ϖ` is
NOT injective modulo `ϖ` (showing that generic-fiber injectivity does not imply Ihara's mod-`ϖ`
injectivity). -/
theorem not_injective_mod_uniformizer_uniformizerDegeneracyMap
    {O : Type*} [CommRing O] {ϖ : O} (hϖ : Irreducible ϖ) :
    ¬ Function.Injective (QuotSMulTop.map ϖ (uniformizerDegeneracyMap O ϖ)) := by
  intro hinj
  have hmk : QuotSMulTop.map ϖ (uniformizerDegeneracyMap O ϖ)
      (Submodule.Quotient.mk ((1 : O), (0 : O))) = 0 := by
    rw [QuotSMulTop.map_apply_mk, mk_quotSMulTop_eq_zero_iff]
    exact ⟨(1, 0), rfl⟩
  have hzero := (map_eq_zero_iff _ hinj).mp hmk
  obtain ⟨⟨a, _⟩, ha⟩ := (mk_quotSMulTop_eq_zero_iff ϖ ((1 : O), (0 : O))).mp hzero
  have ha1 : ϖ * a = 1 := congrArg Prod.fst ha
  exact hϖ.not_isUnit (isUnit_of_dvd_one ⟨a, ha1.symm⟩)

/-- The cokernel of `uniformizerDegeneracyMap O ϖ` contains a nonzero `ϖ`-torsion element. -/
theorem exists_nonzero_uniformizer_torsion_cokernel
    {O : Type*} [CommRing O] {ϖ : O} (hϖ : Irreducible ϖ) :
    ∃ z : (O × O) ⧸ LinearMap.range (uniformizerDegeneracyMap O ϖ),
      z ≠ 0 ∧ ϖ • z = 0 := by
  refine ⟨Submodule.Quotient.mk (1, 0), ?_, ?_⟩
  · intro hz
    rw [Submodule.Quotient.mk_eq_zero] at hz
    rcases hz with ⟨⟨a, _⟩, ha⟩
    have ha1 : ϖ * a = 1 := congrArg Prod.fst ha
    exact hϖ.not_isUnit (isUnit_of_dvd_one ⟨a, ha1.symm⟩)
  · change Submodule.Quotient.mk (ϖ • ((1 : O), (0 : O))) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨(1, 0), rfl⟩

/-- **Sharpness Theorem 2a**: when Ihara mod-`ϖ` injectivity fails, the cokernel
`(O × O) ⧸ LinearMap.range (uniformizerDegeneracyMap O ϖ)` is NOT `O`-torsion-free. -/
theorem not_isTorsionFree_cokernel_uniformizerDegeneracyMap
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) :
    ¬ Module.IsTorsionFree O ((O × O) ⧸ LinearMap.range (uniformizerDegeneracyMap O ϖ)) := by
  intro hTF
  obtain ⟨z, hz0, hzt⟩ := exists_nonzero_uniformizer_torsion_cokernel hϖ
  exact hz0 ((isTorsionFree_iff_uniformizer_smul_eq_zero hϖ).mp hTF z hzt)

/-- **Sharpness Theorem 2b**: `LinearMap.range (uniformizerDegeneracyMap O ϖ)` has NO `O`-module
direct-summand complement in `O × O`. -/
theorem not_exists_isCompl_range_uniformizerDegeneracyMap
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) :
    ¬ ∃ L_perp : Submodule O (O × O),
      IsCompl (LinearMap.range (uniformizerDegeneracyMap O ϖ)) L_perp := by
  rw [← mod_uniformizer_injective_iff_exists_isCompl hϖ
    (injective_uniformizerDegeneracyMap hϖ.ne_zero)]
  exact not_injective_mod_uniformizer_uniformizerDegeneracyMap hϖ

/-- Unconditional concrete specialization of non-saturation on `O = ℤ_[3]`, `ϖ = 3`. -/
theorem not_isTorsionFree_cokernel_padicThree :
    ¬ Module.IsTorsionFree ℤ_[3]
      ((ℤ_[3] × ℤ_[3]) ⧸ LinearMap.range (uniformizerDegeneracyMap ℤ_[3] (3 : ℤ_[3]))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact not_isTorsionFree_cokernel_uniformizerDegeneracyMap PadicInt.irreducible_p

end NonSaturatedSharpness

end ModularityLifting.IharaCongruence.CongruenceModule
