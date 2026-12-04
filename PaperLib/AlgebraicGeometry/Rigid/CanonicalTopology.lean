module

public import PaperLib.AlgebraicGeometry.Rigid.AffinoidLaurentDescent
public import PaperLib.RingTheory.Affinoid.WeierstrassDomain
public import PaperLib.Topology.Sheaves.GTopology.Homeomorph
public import PaperLib.Topology.Sheaves.GTopology.Sheaf
public import Mathlib.RingTheory.Spectrum.Maximal.Topology

import TauCeti.RingTheory.Affinoid.MaximumModulus
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

/-!
# Canonical Topologies, Clopen Subdomains, and Non-Affinoidness of the Open Unit Disc

Over a complete nontrivially normed ultrametric field $K$ and an affinoid $K$-algebra $A$ (retaining
nilpotents, with no chosen norm), this module develops the rational-canonical and affinoid-canonical
topologies on $\mathrm{Sp}(A) = \mathrm{MaximalSpectrum}\,A$, proves continuity of $x \mapsto
|f(x)|$, clopenness of rational/Laurent/Weierstrass domains, Hausdorffness, total separatedness,
Zariski refinement, and open subdomain embeddings, and establishes non-affinoidness of the open unit
disc $\mathbb{D}^-_K$ and van der Put–Schneider non-conservativity of classical points on
$K\langle X_0\rangle$.

## Main declarations

- `TauCeti.AffinoidSubdomain.rationalCanonicalTopology`, `TauCeti.AffinoidSubdomain.openUnitDisc`,
  `TauCeti.AffinoidSubdomain.canonicalTopology`, `TauCeti.AffinoidSubdomain.boundaryExhaustionCover`
- `TauCeti.exists_pow_lt_norm_le`, `TauCeti.mem_rationalDomain_iff_forall_le`,
  `TauCeti.AffinoidSubdomain.continuous_rationalCanonicalTopology_pointNorm`,
  `TauCeti.AffinoidSubdomain.isClopen_rationalCanonicalTopology_of_isRationalDomain`,
  `TauCeti.AffinoidSubdomain.totallySeparatedSpace_rationalCanonicalTopology`,
  `TauCeti.AffinoidSubdomain.isOpenEmbedding_maximalSpectrumComap_canonicalTopology`
- `TauCeti.exists_point_pointNorm_X_pow_eq`,
  `TauCeti.AffinoidSubdomain.rationalCanonicalTopology_lt_zariski_tateOne`,
  `TauCeti.AffinoidSubdomain.not_isAffinoidSubdomainMap_openUnitDisc`,
  `TauCeti.AffinoidSubdomain.not_exists_finite_refinement_boundaryExhaustionCover`,
  `TauCeti.AffinoidSubdomain.not_isConservativeFamilyOfPoints_weakGTopology_tateOne`
-/

public section

open TopologicalSpace Topology _root_.MvPowerSeries

namespace TauCeti

universe u v

section ValueGroupPowerSeparation

private theorem exists_zpow_mem_Ioc {u a : ℝ} (hu : 1 < u) (ha : 0 < a) :
    ∃ z : ℤ, u ^ z ≤ a ∧ a < u ^ (z + 1) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  classical
  by_cases h1 : 1 ≤ a
  · have hex : ∃ n : ℕ, a < u ^ n := pow_unbounded_of_one_lt a hu
    let n := Nat.find hex
    have hn_gt : a < u ^ n := Nat.find_spec hex
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, pow_zero] at hn_gt; linarith
    have hle : u ^ (n - 1) ≤ a := not_lt.mp (Nat.find_min hex (Nat.sub_lt hn_pos one_pos))
    exact ⟨(n - 1 : ℕ), by rwa [zpow_natCast],
      by rwa [show ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) by omega, zpow_natCast]⟩
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt a⁻¹ hu
    have hex : ∃ n : ℕ, a⁻¹ ≤ u ^ n := ⟨k, hk.le⟩
    let n := Nat.find hex
    have hn_ge : a⁻¹ ≤ u ^ n := Nat.find_spec hex
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, pow_zero] at hn_ge; linarith [(one_lt_inv₀ ha).mpr (not_le.mp h1)]
    have hlt : u ^ (n - 1) < a⁻¹ := not_le.mp (Nat.find_min hex (Nat.sub_lt hn_pos one_pos))
    exact ⟨-(n : ℤ), by rw [zpow_neg, zpow_natCast]; exact inv_le_of_inv_le₀ ha hn_ge, by
      rw [show -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      exact lt_inv_of_lt_inv₀ (pow_pos hu0 _) hlt⟩

variable (K : Type*) [NontriviallyNormedField K]

/-- **Multiplicative value-group power separation (strict lower, weak upper)**: for $0 < r < b$,
there exist $m \ge 1$ and $d \in K^\times$ with $r^m < \|d\| \le b^m$. -/
theorem exists_pow_lt_norm_le {r b : ℝ} (hr : 0 < r) (hrb : r < b) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ d : K, d ≠ 0 ∧ r ^ m < ‖d‖ ∧ ‖d‖ ≤ b ^ m := by
  obtain ⟨c, hc₀, hc₁⟩ := NormedField.exists_norm_lt_one K
  have hu : 1 < ‖c‖⁻¹ := (one_lt_inv₀ hc₀).mpr hc₁
  have hbr : 1 < b / r := (one_lt_div hr).mpr hrb
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖c‖⁻¹ hbr
  have hubm : ‖c‖⁻¹ * r ^ (n + 1) < b ^ (n + 1) := (lt_div_iff₀ (pow_pos hr _)).mp <|
    div_pow b r (n + 1) ▸ hn.trans_le (pow_le_pow_right₀ hbr.le (Nat.le_succ n))
  obtain ⟨z, hz_le, hz_gt⟩ := exists_zpow_mem_Ioc hu (pow_pos (hr.trans hrb) (n + 1))
  have hrm_lt : r ^ (n + 1) < (‖c‖⁻¹) ^ z := lt_of_mul_lt_mul_left
    (hubm.trans <| hz_gt.trans_eq <|
      (zpow_add_one₀ (zero_lt_one.trans hu).ne' z).trans (mul_comm _ _)) (zero_lt_one.trans hu).le
  exact ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), c ^ (-z),
    zpow_ne_zero (-z) (norm_pos_iff.mp hc₀), by simpa [zpow_neg] using hrm_lt,
    by simpa [zpow_neg] using hz_le⟩

/-- **Multiplicative value-group power separation (weak lower, strict upper)**: for $0 < r < b$,
there exist $m \ge 1$ and $d \in K^\times$ with $r^m \le \|d\| < b^m$. -/
theorem exists_pow_le_norm_lt {r b : ℝ} (hr : 0 < r) (hrb : r < b) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ d : K, d ≠ 0 ∧ r ^ m ≤ ‖d‖ ∧ ‖d‖ < b ^ m := by
  have hb : 0 < b := hr.trans hrb
  obtain ⟨m, hm, d, hd, hlt, hle⟩ :=
    exists_pow_lt_norm_le K (inv_pos.mpr hb) ((inv_lt_inv₀ hb hr).mpr hrb)
  exact ⟨m, hm, d⁻¹, inv_ne_zero hd,
    by rwa [norm_inv, le_inv_comm₀ (pow_pos hr m) (norm_pos_iff.mpr hd), ← inv_pow],
    by rwa [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hd) (pow_pos hb m), ← inv_pow]⟩

end ValueGroupPowerSeparation

section RationalDomainMembership

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [Algebra K A]

/-- When $g, f_1, \dots, f_m$ generate the unit ideal of $A$, $y \in R(f / g)$ holds iff
$\forall i,\; |f_i(y)| \le |g(y)|$. -/
theorem mem_rationalDomain_iff_forall_le (hA : IsAffinoidAlgebra K A) {m : ℕ} {g : A}
    {f : Fin m → A} (hspan : Ideal.span (insert g (Set.range f)) = ⊤) {y : MaximalSpectrum A} :
    y ∈ rationalDomain K g f ↔ ∀ i, pointNorm K y (f i) ≤ pointNorm K y g := by
  rw [mem_rationalDomain]; refine ⟨fun h ↦ h.2, fun hle ↦ ⟨fun hg0 ↦ ?_, hle⟩⟩
  refine y.isMaximal.ne_top (top_unique (hspan ▸ Ideal.span_le.mpr ?_))
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact hA.pointNorm_eq_zero_iff.mp hg0
  · exact hA.pointNorm_eq_zero_iff.mp (le_antisymm ((hle i).trans_eq hg0) (pointNorm_nonneg _))

end RationalDomainMembership

namespace AffinoidSubdomain

open PaperLib.AffinoidSubdomain

section RationalCanonicalDefs

/-- **The rational-canonical topology** $\tau_{\mathrm{rat}}$ generated by rational domains. -/
@[instance_reducible] def rationalCanonicalTopology (K : Type*) [NontriviallyNormedField K]
    (A : Type u) [CommRing A] [Algebra K A] : TopologicalSpace (MaximalSpectrum A) :=
  generateFrom {U : Set (MaximalSpectrum A) | IsRationalDomain K U}

/-- **The affinoid-canonical topology** $\tau_{\mathrm{can}}$ generated by affinoid subdomains. -/
@[instance_reducible] def canonicalTopology (K : Type*) [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (A : Type u) [CommRing A] [Algebra K A] :
    TopologicalSpace (MaximalSpectrum A) :=
  generateFrom (Set.range (setEmbedding (K := K) (A := A)))

end RationalCanonicalDefs

section RationalCanonicalBasic

variable {K : Type*} [NontriviallyNormedField K] {A : Type u} [CommRing A] [Algebra K A]

variable (K A) in
/-- Explicit `generateFrom` formula for `rationalCanonicalTopology`. -/
theorem rationalCanonicalTopology_def :
    rationalCanonicalTopology K A =
      generateFrom {U : Set (MaximalSpectrum A) | IsRationalDomain K U} := (rfl)

/-- Every rational domain is open in `rationalCanonicalTopology K A`. -/
theorem isOpen_rationalCanonicalTopology_of_isRationalDomain
    {U : Set (MaximalSpectrum A)} (hU : IsRationalDomain K U) :
    IsOpen[rationalCanonicalTopology K A] U := isOpen_generateFrom_of_mem hU

end RationalCanonicalBasic

section CanonicalBasic

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A]

variable (K A) in
/-- Explicit `generateFrom` formula for `canonicalTopology`. -/
theorem canonicalTopology_def :
    canonicalTopology K A = generateFrom (Set.range (setEmbedding (K := K) (A := A))) := (rfl)

/-- Every affinoid subdomain is open in `canonicalTopology K A`. -/
theorem isOpen_canonicalTopology_coe (U : AffinoidSubdomain K A) :
    IsOpen[canonicalTopology K A] (U : Set (MaximalSpectrum A)) :=
  isOpen_generateFrom_of_mem ⟨U, setEmbedding_apply U⟩

/-- Every subset represented by an affinoid subdomain map is open in `canonicalTopology K A`. -/
theorem isOpen_canonicalTopology_of_isAffinoidSubdomainMap {B : Type u} [CommRing B] [Algebra K B]
    {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)} (hφ : IsAffinoidSubdomainMap φ U) :
    IsOpen[canonicalTopology K A] U := coe_ofMap hφ ▸ isOpen_canonicalTopology_coe (ofMap hφ)

end CanonicalBasic

section DiscDefs

variable (K : Type v) [NontriviallyNormedField K] [IsUltrametricDist K]

local notation "T₁" => IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))
local notation "X₀" => (Subtype.mk (X (0 : Fin 1)) (isRestricted_X _ (0 : Fin 1)) : T₁)

/-- **The rigid open unit disc** $\mathbb{D}^-_K = \{x \mid |X_0(x)| < 1\}$. -/
def openUnitDisc : Set (MaximalSpectrum T₁) := {x | pointNorm K x X₀ < 1}

/-- Explicit set-comprehension formula for `openUnitDisc K`. -/
theorem openUnitDisc_def :
    openUnitDisc K = {x : MaximalSpectrum T₁ | pointNorm K x X₀ < 1} := (rfl)

/-- Membership criterion for the rigid open unit disc `openUnitDisc K`. -/
@[simp, grind =] theorem mem_openUnitDisc {x : MaximalSpectrum T₁} :
    x ∈ openUnitDisc K ↔ pointNorm K x X₀ < 1 := Iff.rfl

variable {K} [CompleteSpace K]

local instance instFactIsAffinoidAlgebraTateCanonicalOne {σ : Type*} [Finite σ] :
    Fact (IsAffinoidAlgebra K (IsRestricted.subring (R := K) (fun _ : σ ↦ (1 : ℝ)))) :=
  PaperLib.AffinoidSubdomain.instFactIsAffinoidAlgebraTate

/-- **The boundary-exhaustion cover** $\mathcal{C}_c$ of $\mathrm{Sp}(K\langle X_0\rangle)$. -/
noncomputable def boundaryExhaustionCover (c : K) : Set (AffinoidSubdomain K T₁) :=
  (Set.range fun m : ℕ ↦ laurentLe (c⁻¹ • X₀ ^ (m + 1))) ∪ {laurentEq X₀}

/-- Explicit formula for `boundaryExhaustionCover c`. -/
theorem boundaryExhaustionCover_def (c : K) : boundaryExhaustionCover c =
    (Set.range fun m : ℕ ↦ laurentLe (c⁻¹ • X₀ ^ (m + 1))) ∪ {laurentEq X₀} := (rfl)

/-- Membership criterion for the boundary-exhaustion cover `boundaryExhaustionCover c`. -/
@[grind =] theorem mem_boundaryExhaustionCover {c : K} {U : AffinoidSubdomain K T₁} :
    U ∈ boundaryExhaustionCover c ↔
      (∃ m : ℕ, laurentLe (c⁻¹ • X₀ ^ (m + 1)) = U) ∨ U = laurentEq X₀ := by
  rw [boundaryExhaustionCover_def, Set.mem_union, Set.mem_range, Set.mem_singleton_iff]

end DiscDefs

section FunctorialRational

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A]

/-- **Functoriality for `rationalCanonicalTopology`**: $\varphi^* : \mathrm{Sp}(B) \to
\mathrm{Sp}(A)$ is continuous for every $\varphi : A \to B$ into an affinoid $K$-algebra $B$. -/
theorem continuous_maximalSpectrumComap_rationalCanonicalTopology {B : Type*} [CommRing B]
    [Algebra K B] (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B) :
    @Continuous _ _ (rationalCanonicalTopology K B) (rationalCanonicalTopology K A)
      (hB.maximalSpectrumComap φ) := by
  let _ : TopologicalSpace (MaximalSpectrum A) := rationalCanonicalTopology K A
  let _ : TopologicalSpace (MaximalSpectrum B) := rationalCanonicalTopology K B
  rw [rationalCanonicalTopology_def K A, continuous_generateFrom_iff]
  exact fun _ hU ↦ isOpen_rationalCanonicalTopology_of_isRationalDomain (hU.preimage hB φ)

end FunctorialRational

section ClopenHausdorffFunctorial

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]

/-- Rational domains form a topological basis for `rationalCanonicalTopology K A`. -/
theorem isTopologicalBasis_rationalDomain :
    @IsTopologicalBasis _ (rationalCanonicalTopology K A) {U | IsRationalDomain K U} :=
  @isTopologicalBasis_of_subbasis_of_finiteInter _ (rationalCanonicalTopology K A) _ rfl
    ⟨IsRationalDomain.univ, fun _ hU _ hV ↦ hU.inter hA.out hV⟩

/-- Affinoid subdomains form a topological basis for `canonicalTopology K A`. -/
theorem isTopologicalBasis_range_setEmbedding :
    @IsTopologicalBasis _ (canonicalTopology K A) (Set.range (setEmbedding (K := K) (A := A))) :=
  (weakGTopology (K := K) (A := A)).isTopologicalBasis_range

/-- **The affinoid-canonical topology refines the rational-canonical topology.** -/
theorem canonicalTopology_le_rationalCanonicalTopology :
    canonicalTopology K A ≤ rationalCanonicalTopology K A :=
  le_generateFrom fun _ hU ↦ let ⟨_, g, f, hspan, hEq⟩ := isRationalDomain_iff.mp hU
    hEq ▸ coe_rational (K := K) g f hspan ▸ isOpen_canonicalTopology_coe (rational g f hspan)

/-- Every open set of `rationalCanonicalTopology K A` is open in `canonicalTopology K A`. -/
theorem isOpen_canonicalTopology_of_isOpen_rationalCanonicalTopology {U : Set (MaximalSpectrum A)}
    (hU : IsOpen[rationalCanonicalTopology K A] U) : IsOpen[canonicalTopology K A] U :=
  canonicalTopology_le_rationalCanonicalTopology U hU

/-- **Agreement of `canonicalTopology K A` opens with strong weak-site admissible opens.** -/
theorem isOpen_canonicalTopology_iff_mem_range_generatedOpensEmbedding
    {U : Set (MaximalSpectrum A)} :
    IsOpen[canonicalTopology K A] U ↔
      U ∈ Set.range (GTopology.generatedOpensEmbedding (setEmbedding (K := K) (A := A))) := by
  let ι := setEmbedding (K := K) (A := A)
  let _ : TopologicalSpace (MaximalSpectrum A) := generateFrom (Set.range ι)
  refine ⟨fun hU ↦ ⟨⟨U, hU⟩, GTopology.generatedOpensEmbedding_apply (ι := ι) ⟨U, hU⟩⟩, ?_⟩
  rintro ⟨V, rfl⟩; rw [GTopology.generatedOpensEmbedding_apply]
  exact @Opens.isOpen _ (generateFrom (Set.range ι)) V

/-- The admissible opens of `weakGTopology.finestSlightlyFiner` generate `canonicalTopology K A`. -/
theorem generateFrom_finestSlightlyFiner_weakGTopology_eq :
    generateFrom (Set.range (GTopology.generatedOpensEmbedding (setEmbedding (K := K) (A := A)))) =
      canonicalTopology K A :=
  PaperLib.GTopology.SlightlyFiner.generateFrom_eq
    (weakGTopology (K := K) (A := A)).slightlyFiner_finestSlightlyFiner

/-- Strict sublevel sets $\{x \mid |f(x)| < r\}$ are open in `rationalCanonicalTopology K A`. -/
theorem isOpen_rationalCanonicalTopology_pointNorm_lt (f : A) (r : ℝ) :
    IsOpen[rationalCanonicalTopology K A] {x : MaximalSpectrum A | pointNorm K x f < r} := by
  let _ : TopologicalSpace (MaximalSpectrum A) := rationalCanonicalTopology K A
  rw [(isTopologicalBasis_rationalDomain (K := K) (A := A)).isOpen_iff]
  intro x hx; have hr : 0 < r := (pointNorm_nonneg f).trans_lt hx
  rcases (pointNorm_nonneg (K := K) (x := x) f).eq_or_lt with h0 | hpos
  · obtain ⟨d, hd0, hdr⟩ := NormedField.exists_norm_lt K hr
    refine ⟨weierstrassDomain K (fun _ : Fin 1 ↦ d⁻¹ • f),
      (isWeierstrassDomain_weierstrassDomain _).isRationalDomain,
      by simp [MaximalSpectrum.pointNorm_smul, ← h0], fun y hy ↦ ?_⟩
    have hle := mem_weierstrassDomain.mp hy 0
    rw [MaximalSpectrum.pointNorm_smul, norm_inv, inv_mul_le_iff₀ hd0, mul_one] at hle
    exact hle.trans_lt hdr
  · obtain ⟨m, _, d, hd_ne, hle, hlt⟩ := exists_pow_le_norm_lt K hpos hx
    have hd0 : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    refine ⟨weierstrassDomain K (fun _ : Fin 1 ↦ d⁻¹ • f ^ m),
      (isWeierstrassDomain_weierstrassDomain _).isRationalDomain, ?_, fun y hy ↦ ?_⟩
    · rw [mem_weierstrassDomain]; intro _
      rwa [MaximalSpectrum.pointNorm_smul, MaximalSpectrum.pointNorm_pow, norm_inv,
        inv_mul_le_iff₀ hd0, mul_one]
    · have hy_le := mem_weierstrassDomain.mp hy 0
      rw [MaximalSpectrum.pointNorm_smul, MaximalSpectrum.pointNorm_pow, norm_inv,
        inv_mul_le_iff₀ hd0, mul_one] at hy_le
      change pointNorm K y f < r; by_contra! hge
      exact (hy_le.trans_lt hlt).not_ge (pow_le_pow_left₀ hr.le hge m)

/-- Strict sublevel sets $\{x \mid |f(x)| < r\}$ are open in `canonicalTopology K A`. -/
theorem isOpen_canonicalTopology_pointNorm_lt (f : A) (r : ℝ) :
    IsOpen[canonicalTopology K A] {x : MaximalSpectrum A | pointNorm K x f < r} :=
  isOpen_canonicalTopology_of_isOpen_rationalCanonicalTopology
    (isOpen_rationalCanonicalTopology_pointNorm_lt f r)

/-- Strict superlevel sets $\{x \mid r < |f(x)|\}$ are open in `rationalCanonicalTopology K A`. -/
theorem isOpen_rationalCanonicalTopology_lt_pointNorm (f : A) (r : ℝ) :
    IsOpen[rationalCanonicalTopology K A] {x : MaximalSpectrum A | r < pointNorm K x f} := by
  let _ : TopologicalSpace (MaximalSpectrum A) := rationalCanonicalTopology K A
  rcases lt_or_ge r 0 with hrneg | hr0
  · have huniv : {x : MaximalSpectrum A | r < pointNorm K x f} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ hrneg.trans_le (pointNorm_nonneg f)
    exact huniv ▸ isOpen_univ
  · rw [(isTopologicalBasis_rationalDomain (K := K) (A := A)).isOpen_iff]
    intro x hx; rcases hr0.eq_or_lt with rfl | hrpos
    · obtain ⟨d, hd0, hdx⟩ := NormedField.exists_norm_lt K hx
      refine ⟨laurentDomain K (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ d⁻¹ • f),
        .of_laurentDomain hA.out _ _, ?_, fun y hy ↦ hd0.trans_le ?_⟩
      · rw [mem_laurentDomain]; refine ⟨fun i ↦ Fin.elim0 i, fun _ ↦ ?_⟩
        rw [MaximalSpectrum.pointNorm_smul, norm_inv, le_inv_mul_iff₀ hd0, mul_one]; exact hdx.le
      · simpa [MaximalSpectrum.pointNorm_smul, norm_inv, le_inv_mul_iff₀ hd0] using
          (mem_laurentDomain.mp hy).2 0
    · obtain ⟨m, _, d, hd_ne, hlt, hle⟩ := exists_pow_lt_norm_le K hrpos hx
      have hd0 : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
      refine ⟨laurentDomain K (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ d⁻¹ • f ^ m),
        .of_laurentDomain hA.out _ _, ?_, fun y hy ↦ ?_⟩
      · rw [mem_laurentDomain]; refine ⟨fun i ↦ Fin.elim0 i, fun _ ↦ ?_⟩
        rwa [MaximalSpectrum.pointNorm_smul, MaximalSpectrum.pointNorm_pow, norm_inv,
          le_inv_mul_iff₀ hd0, mul_one]
      · have h1 : ‖d‖ ≤ pointNorm K y f ^ m := by
          simpa [MaximalSpectrum.pointNorm_smul, MaximalSpectrum.pointNorm_pow, norm_inv,
            le_inv_mul_iff₀ hd0] using (mem_laurentDomain.mp hy).2 0
        change r < pointNorm K y f; by_contra! hle_r
        exact (hlt.trans_le h1).not_ge (pow_le_pow_left₀ (pointNorm_nonneg f) hle_r m)

/-- Strict superlevel sets $\{x \mid r < |f(x)|\}$ are open in `canonicalTopology K A`. -/
theorem isOpen_canonicalTopology_lt_pointNorm (f : A) (r : ℝ) :
    IsOpen[canonicalTopology K A] {x : MaximalSpectrum A | r < pointNorm K x f} :=
  isOpen_canonicalTopology_of_isOpen_rationalCanonicalTopology
    (isOpen_rationalCanonicalTopology_lt_pointNorm f r)

/-- **Point-norm evaluation $x \mapsto |f(x)|$ is continuous for `rationalCanonicalTopology`.** -/
theorem continuous_rationalCanonicalTopology_pointNorm (f : A) :
    @Continuous _ _ (rationalCanonicalTopology K A) _ (fun x ↦ pointNorm K x f) := by
  let _ : TopologicalSpace (MaximalSpectrum A) := rationalCanonicalTopology K A
  exact OrderTopology.continuous_iff.mpr fun r ↦
    ⟨isOpen_rationalCanonicalTopology_lt_pointNorm f r,
      isOpen_rationalCanonicalTopology_pointNorm_lt f r⟩

/-- **Point-norm evaluation $x \mapsto |f(x)|$ is continuous for `canonicalTopology`.** -/
theorem continuous_canonicalTopology_pointNorm (f : A) :
    @Continuous _ _ (canonicalTopology K A) _ (fun x ↦ pointNorm K x f) := by
  let _ : TopologicalSpace (MaximalSpectrum A) := canonicalTopology K A
  exact OrderTopology.continuous_iff.mpr fun r ↦
    ⟨isOpen_canonicalTopology_lt_pointNorm f r, isOpen_canonicalTopology_pointNorm_lt f r⟩

/-- **Every rational domain is clopen in `rationalCanonicalTopology K A`.** -/
theorem isClopen_rationalCanonicalTopology_of_isRationalDomain {U : Set (MaximalSpectrum A)}
    (hU : IsRationalDomain K U) : @IsClopen _ (rationalCanonicalTopology K A) U := by
  let _ : TopologicalSpace (MaximalSpectrum A) := rationalCanonicalTopology K A
  refine ⟨?_, isOpen_rationalCanonicalTopology_of_isRationalDomain hU⟩
  obtain ⟨m, g, f, hspan, rfl⟩ := isRationalDomain_iff.mp hU
  have heq : rationalDomain K g f =
      ⋂ i : Fin m, {y : MaximalSpectrum A | pointNorm K y (f i) ≤ pointNorm K y g} := by
    ext y; simp [mem_rationalDomain_iff_forall_le hA.out hspan]
  exact heq ▸ isClosed_iInter fun i ↦ isClosed_le
    (continuous_rationalCanonicalTopology_pointNorm (f i))
    (continuous_rationalCanonicalTopology_pointNorm g)

/-- **Every rational domain is clopen in `canonicalTopology K A`.** -/
theorem isClopen_canonicalTopology_of_isRationalDomain {U : Set (MaximalSpectrum A)}
    (hU : IsRationalDomain K U) : @IsClopen _ (canonicalTopology K A) U := by
  obtain ⟨hcl, hop⟩ := isClopen_rationalCanonicalTopology_of_isRationalDomain hU
  have hcl_op : IsOpen[rationalCanonicalTopology K A] Uᶜ :=
    @isOpen_compl_iff _ U (rationalCanonicalTopology K A) |>.mpr hcl
  exact ⟨@isOpen_compl_iff _ U (canonicalTopology K A) |>.mp
    (canonicalTopology_le_rationalCanonicalTopology Uᶜ hcl_op),
    canonicalTopology_le_rationalCanonicalTopology U hop⟩

/-- Every Laurent domain $L(f, g^{-1})$ is clopen in `rationalCanonicalTopology K A`. -/
theorem isClopen_rationalCanonicalTopology_laurentDomain {r s : ℕ} (f : Fin r → A)
    (g : Fin s → A) : @IsClopen _ (rationalCanonicalTopology K A) (laurentDomain K f g) :=
  isClopen_rationalCanonicalTopology_of_isRationalDomain (.of_laurentDomain hA.out f g)

/-- Every Laurent domain $L(f, g^{-1})$ is clopen in `canonicalTopology K A`. -/
theorem isClopen_canonicalTopology_laurentDomain {r s : ℕ} (f : Fin r → A) (g : Fin s → A) :
    @IsClopen _ (canonicalTopology K A) (laurentDomain K f g) :=
  isClopen_canonicalTopology_of_isRationalDomain (.of_laurentDomain hA.out f g)

/-- Every Weierstrass domain $W(f)$ is clopen in `rationalCanonicalTopology K A`. -/
theorem isClopen_rationalCanonicalTopology_of_isWeierstrassDomain {U : Set (MaximalSpectrum A)}
    (hU : IsWeierstrassDomain K U) : @IsClopen _ (rationalCanonicalTopology K A) U :=
  isClopen_rationalCanonicalTopology_of_isRationalDomain hU.isRationalDomain

/-- Every Weierstrass domain $W(f)$ is clopen in `canonicalTopology K A`. -/
theorem isClopen_canonicalTopology_of_isWeierstrassDomain {U : Set (MaximalSpectrum A)}
    (hU : IsWeierstrassDomain K U) : @IsClopen _ (canonicalTopology K A) U :=
  isClopen_canonicalTopology_of_isRationalDomain hU.isRationalDomain

private theorem exists_weierstrass_sep_of_ne {x y : MaximalSpectrum A} (hxy : x ≠ y) :
    ∃ g : A, x ∈ weierstrassDomain K (fun _ : Fin 1 ↦ g) ∧
      y ∉ weierstrassDomain K (fun _ : Fin 1 ↦ g) := by
  obtain ⟨f, hfx, hfy⟩ := Set.not_subset.mp fun hle : x.asIdeal ≤ y.asIdeal ↦
    hxy (MaximalSpectrum.ext (x.isMaximal.eq_of_le y.isMaximal.ne_top hle))
  obtain ⟨d, hd0, hdy⟩ := NormedField.exists_norm_lt K
    ((pointNorm_nonneg f).lt_of_ne' (mt hA.out.pointNorm_eq_zero_iff.mp hfy))
  refine ⟨d⁻¹ • f, by rw [mem_weierstrassDomain]; intro _; simp [MaximalSpectrum.pointNorm_smul,
    hA.out.pointNorm_eq_zero_iff.mpr hfx], fun hyW ↦ hdy.not_ge ?_⟩
  simpa [MaximalSpectrum.pointNorm_smul, norm_inv, inv_mul_le_iff₀ hd0] using
    mem_weierstrassDomain.mp hyW 0

/-- **`(MaximalSpectrum A, rationalCanonicalTopology K A)` is totally separated.** -/
theorem totallySeparatedSpace_rationalCanonicalTopology :
    @TotallySeparatedSpace _ (rationalCanonicalTopology K A) :=
  @totallySeparatedSpace_iff_exists_isClopen _ (rationalCanonicalTopology K A) |>.mpr fun _ _ hxy ↦
    let ⟨_, hx, hy⟩ := exists_weierstrass_sep_of_ne (K := K) hxy
    ⟨_, isClopen_rationalCanonicalTopology_of_isWeierstrassDomain
      (isWeierstrassDomain_weierstrassDomain _), hx, hy⟩

/-- **`(MaximalSpectrum A, canonicalTopology K A)` is totally separated.** -/
theorem totallySeparatedSpace_canonicalTopology :
    @TotallySeparatedSpace _ (canonicalTopology K A) :=
  @totallySeparatedSpace_iff_exists_isClopen _ (canonicalTopology K A) |>.mpr fun _ _ hxy ↦
    let ⟨_, hx, hy⟩ := exists_weierstrass_sep_of_ne (K := K) hxy
    ⟨_, isClopen_canonicalTopology_of_isWeierstrassDomain
      (isWeierstrassDomain_weierstrassDomain _), hx, hy⟩

/-- **`(MaximalSpectrum A, rationalCanonicalTopology K A)` is Hausdorff (`T2Space`).** -/
theorem t2Space_rationalCanonicalTopology : @T2Space _ (rationalCanonicalTopology K A) := by
  let _ : TopologicalSpace (MaximalSpectrum A) := rationalCanonicalTopology K A
  have _ := totallySeparatedSpace_rationalCanonicalTopology (K := K) (A := A)
  exact ⟨fun _ _ hxy ↦ let ⟨U, hU, hx, hy⟩ := totallySeparatedSpace_iff_exists_isClopen.mp ‹_› hxy
    ⟨U, Uᶜ, hU.2, hU.compl.2, hx, hy, disjoint_compl_right⟩⟩

/-- **`(MaximalSpectrum A, canonicalTopology K A)` is Hausdorff (`T2Space`).** -/
theorem t2Space_canonicalTopology : @T2Space _ (canonicalTopology K A) := by
  let _ : TopologicalSpace (MaximalSpectrum A) := canonicalTopology K A
  have _ := totallySeparatedSpace_canonicalTopology (K := K) (A := A)
  exact ⟨fun _ _ hxy ↦ let ⟨U, hU, hx, hy⟩ := totallySeparatedSpace_iff_exists_isClopen.mp ‹_› hxy
    ⟨U, Uᶜ, hU.2, hU.compl.2, hx, hy, disjoint_compl_right⟩⟩

private theorem isTopologicalBasis_zariski_basicOpen (R : Type*) [CommRing R] :
    @IsTopologicalBasis (MaximalSpectrum R) inferInstance
      (Set.range fun r : R ↦ MaximalSpectrum.toPrimeSpectrum ⁻¹'
        (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R))) := by
  convert Topology.IsInducing.isTopologicalBasis
    (f := @MaximalSpectrum.toPrimeSpectrum R _) ⟨rfl⟩ PrimeSpectrum.isTopologicalBasis_basic_opens
  ext s; simp

/-- **The rational-canonical topology refines the Zariski topology** on `MaximalSpectrum A`. -/
theorem rationalCanonicalTopology_le_zariski :
    rationalCanonicalTopology K A ≤ (inferInstance : TopologicalSpace (MaximalSpectrum A)) := by
  rw [(isTopologicalBasis_zariski_basicOpen A).eq_generateFrom, le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨f, rfl⟩
  have heq : MaximalSpectrum.toPrimeSpectrum ⁻¹'
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) =
      {x : MaximalSpectrum A | 0 < pointNorm K x f} := by
    ext x; change f ∉ x.asIdeal ↔ 0 < pointNorm K x f; rw [← hA.out.pointNorm_eq_zero_iff]
    exact ⟨fun h ↦ (pointNorm_nonneg f).lt_of_ne' h, fun h ↦ h.ne'⟩
  change IsOpen[rationalCanonicalTopology K A] (MaximalSpectrum.toPrimeSpectrum ⁻¹' _)
  rw [heq]; exact isOpen_rationalCanonicalTopology_lt_pointNorm f 0

/-- **The affinoid-canonical topology refines the Zariski topology** on `MaximalSpectrum A`. -/
theorem canonicalTopology_le_zariski :
    canonicalTopology K A ≤ (inferInstance : TopologicalSpace (MaximalSpectrum A)) :=
  canonicalTopology_le_rationalCanonicalTopology.trans rationalCanonicalTopology_le_zariski

/-- Every Zariski-open subset of `MaximalSpectrum A` is open in `rationalCanonicalTopology K A`. -/
theorem isOpen_rationalCanonicalTopology_of_isOpen_zariski {U : Set (MaximalSpectrum A)}
    (hU : IsOpen U) : IsOpen[rationalCanonicalTopology K A] U :=
  rationalCanonicalTopology_le_zariski U hU

/-- Every Zariski-open subset of `MaximalSpectrum A` is open in `canonicalTopology K A`. -/
theorem isOpen_canonicalTopology_of_isOpen_zariski {U : Set (MaximalSpectrum A)}
    (hU : IsOpen U) : IsOpen[canonicalTopology K A] U := canonicalTopology_le_zariski U hU

/-- **Functoriality for `canonicalTopology`**: $\varphi^* : \mathrm{Sp}(B) \to \mathrm{Sp}(A)$ is
continuous for every $\varphi : A \to B$ between affinoid $K$-algebras. -/
theorem continuous_maximalSpectrumComap_canonicalTopology {B : Type u} [CommRing B] [Algebra K B]
    [hB : Fact (IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B) :
    @Continuous _ _ (canonicalTopology K B) (canonicalTopology K A)
      (hB.out.maximalSpectrumComap φ) := by
  let _ : TopologicalSpace (MaximalSpectrum A) := canonicalTopology K A
  let _ : TopologicalSpace (MaximalSpectrum B) := canonicalTopology K B
  rw [canonicalTopology_def K A, continuous_generateFrom_iff]
  rintro _ ⟨U, rfl⟩; rw [setEmbedding_apply, ← coe_comap U φ]
  exact isOpen_canonicalTopology_coe (U.comap φ)

/-- **Open subdomain embedding for `canonicalTopology`**. -/
theorem isOpenEmbedding_maximalSpectrumComap_canonicalTopology
    {B : Type u} [CommRing B] [Algebra K B] [hB : Fact (IsAffinoidAlgebra K B)]
    {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)} (hφ : IsAffinoidSubdomainMap φ U) :
    @Topology.IsOpenEmbedding _ _ (canonicalTopology K B) (canonicalTopology K A)
      (hB.out.maximalSpectrumComap φ) ∧ Set.range (hB.out.maximalSpectrumComap φ) = U := by
  let _ : TopologicalSpace (MaximalSpectrum A) := canonicalTopology K A
  let _ : TopologicalSpace (MaximalSpectrum B) := canonicalTopology K B
  refine ⟨.of_continuous_injective_isOpenMap (continuous_maximalSpectrumComap_canonicalTopology φ)
    (hφ.maximalSpectrumComap_injective hA.out)
    ((isTopologicalBasis_range_setEmbedding (K := K) (A := B)).isOpenMap_iff.mpr ?_),
    hφ.range_maximalSpectrumComap hA.out⟩
  rintro _ ⟨W, rfl⟩; rw [setEmbedding_apply]
  exact isOpen_canonicalTopology_of_isAffinoidSubdomainMap (hφ.comp hA.out W.isAffinoidSubdomainMap)

/-- **Open subdomain embedding for `rationalCanonicalTopology`**. -/
theorem isOpenEmbedding_maximalSpectrumComap_rationalCanonicalTopology
    {B : Type u} [CommRing B] [Algebra K B] [hB : Fact (IsAffinoidAlgebra K B)]
    {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)} (hφ : IsAffinoidSubdomainMap φ U)
    (hU : IsRationalDomain K U) :
    @Topology.IsOpenEmbedding _ _ (rationalCanonicalTopology K B) (rationalCanonicalTopology K A)
      (hB.out.maximalSpectrumComap φ) ∧ Set.range (hB.out.maximalSpectrumComap φ) = U := by
  let _ : TopologicalSpace (MaximalSpectrum A) := rationalCanonicalTopology K A
  let _ : TopologicalSpace (MaximalSpectrum B) := rationalCanonicalTopology K B
  exact ⟨.of_continuous_injective_isOpenMap
    (continuous_maximalSpectrumComap_rationalCanonicalTopology hB.out φ)
    (hφ.maximalSpectrumComap_injective hA.out)
    ((isTopologicalBasis_rationalDomain (K := K) (A := B)).isOpenMap_iff.mpr fun _ hV ↦
      isOpen_rationalCanonicalTopology_of_isRationalDomain
        (IsRationalDomain.image hA.out hφ hU hV)),
    hφ.range_maximalSpectrumComap hA.out⟩

end ClopenHausdorffFunctorial

end AffinoidSubdomain

section FieldRoot

variable {K : Type v} [NontriviallyNormedField K]

local notation "T₁" => IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))
local notation "X₀" => (Subtype.mk (X (0 : Fin 1)) (isRestricted_X _ (0 : Fin 1)) : T₁)

private theorem pointNorm_field_eq_spectralNorm {E : Type*} [Field E] [Algebra K E]
    (𝔫 : MaximalSpectrum E) (z : E) : pointNorm K 𝔫 z = spectralNorm K E z := by
  have h𝔫 : 𝔫.asIdeal = ⊥ := (Ideal.bot_isMaximal.eq_of_le 𝔫.isMaximal.ne_top bot_le).symm
  rw [pointNorm_eq_spectralNorm (ψ := AlgHom.id K E) (by simp [h𝔫]), AlgHom.id_apply]

variable [IsUltrametricDist K] [CompleteSpace K]

private theorem exists_affinoid_adjoinRoot_map {p : Polynomial K} (hp_monic : p.Monic)
    [Fact (Irreducible p)] (hα_lt_one : spectralNorm K (AdjoinRoot p) (AdjoinRoot.root p) < 1) :
    ∃ (_ : IsAffinoidAlgebra K (AdjoinRoot p)) (ψ : T₁ →ₐ[K] AdjoinRoot p),
      ψ X₀ = AdjoinRoot.root p := by
  let E := AdjoinRoot p
  have : FiniteDimensional K E := (AdjoinRoot.powerBasis' hp_monic).finite
  let _ : NormedField E := spectralNorm.normedField K E
  let _ : NormedAlgebra K E := spectralNorm.normedAlgebra K E
  have : IsUltrametricDist E := .isUltrametricDist_of_isNonarchimedean_norm fun a b ↦
    isNonarchimedean_spectralNorm (K := K) (L := E) a b
  have : CompleteSpace E := FiniteDimensional.completeSpace K E
  let α : E := AdjoinRoot.root p
  have hα_le : ‖α‖ ≤ 1 := (NormedAlgebra.norm_eq_spectralNorm K α).trans_le hα_lt_one.le
  let ψ : T₁ →ₐ[K] E :=
    { toRingHom := MvPowerSeries.restrictedEval₂ (algebraMap K E) (fun _ : Fin 1 ↦ α)
        (fun s ↦ (norm_algebraMap' E s).le) (fun _ ↦ hα_le)
      commutes' := MvPowerSeries.restrictedEval₂_algebraMap _ _ _ _ }
  have hψX : ψ X₀ = α := MvPowerSeries.restrictedEval₂_X (algebraMap K E) (fun _ : Fin 1 ↦ α)
    (fun s ↦ (norm_algebraMap' E s).le) (fun _ ↦ hα_le) 0
  refine ⟨isAffinoidAlgebra_tate.of_surjective ψ fun z ↦
    AdjoinRoot.induction_on p z fun q ↦ ⟨Polynomial.aeval X₀ q, ?_⟩, ψ, hψX⟩
  rw [← AlgHom.comp_apply, show ψ.comp (Polynomial.aeval X₀) = Polynomial.aeval α from
    Polynomial.algHom_ext (by simp [hψX]), AdjoinRoot.aeval_eq]

private theorem exists_affinoid_field_root_map {c : K} (hc₁ : ‖c‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (E : Type v) (_ : Field E) (_ : Algebra K E) (hE : IsAffinoidAlgebra K E) (ψ : T₁ →ₐ[K] E),
      ∀ 𝔫 : MaximalSpectrum E, pointNorm K (hE.maximalSpectrumComap ψ 𝔫) X₀ ^ k = ‖c‖ := by
  classical
  obtain ⟨p, hp_monic, hp_irr, q, hq⟩ := Polynomial.exists_monic_irreducible_factor
    (Polynomial.X ^ k - Polynomial.C c) fun hu ↦ (Nat.one_le_iff_ne_zero.mp hk)
      (Polynomial.natDegree_X_pow_sub_C (n := k) c ▸ Polynomial.natDegree_eq_zero_of_isUnit hu)
  let _ : Fact (Irreducible p) := ⟨hp_irr⟩
  have : FiniteDimensional K (AdjoinRoot p) := (AdjoinRoot.powerBasis' hp_monic).finite
  let α : AdjoinRoot p := AdjoinRoot.root p
  have hα_pow : α ^ k = algebraMap K (AdjoinRoot p) c := sub_eq_zero.mp <| by
    simpa [map_sub, map_pow] using show Polynomial.aeval α (Polynomial.X ^ k - Polynomial.C c) = 0
      by rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hspec_pow : spectralNorm K (AdjoinRoot p) α ^ k = ‖c‖ := by
    rw [← isPowMul_spectralNorm α hk, hα_pow, spectralNorm_extends]
  obtain ⟨hE, ψ, hψX⟩ := exists_affinoid_adjoinRoot_map hp_monic
    (by by_contra! hge; linarith [one_le_pow₀ (n := k) hge])
  refine ⟨AdjoinRoot p, inferInstance, inferInstance, hE, ψ, fun 𝔫 ↦ ?_⟩
  rw [hE.pointNorm_maximalSpectrumComap, hψX, pointNorm_field_eq_spectralNorm, hspec_pow]

/-- **Classical points of prescribed root norm on $K\langle X_0\rangle$**: for $\|c\| < 1$ and
$k \ge 1$, there exists $x \in \mathrm{Sp}(K\langle X_0\rangle)$ with $|X_0(x)|^k = \|c\|$. -/
theorem exists_point_pointNorm_X_pow_eq {c : K} (hc₁ : ‖c‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ x : MaximalSpectrum T₁, pointNorm K x X₀ ^ k = ‖c‖ :=
  let ⟨_, _, _, hE, ψ, hpow⟩ := exists_affinoid_field_root_map hc₁ hk
  ⟨hE.maximalSpectrumComap ψ ⟨⊥, Ideal.bot_isMaximal⟩, hpow ⟨⊥, Ideal.bot_isMaximal⟩⟩

end FieldRoot

namespace AffinoidSubdomain

open PaperLib.AffinoidSubdomain

section TateOneTheorems

variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

local instance instFactIsAffinoidAlgebraTateCanonicalTwo {σ : Type*} [Finite σ] :
    Fact (IsAffinoidAlgebra K (IsRestricted.subring (R := K) (fun _ : σ ↦ (1 : ℝ)))) :=
  PaperLib.AffinoidSubdomain.instFactIsAffinoidAlgebraTate

local notation "T₁" => IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))
local notation "X₀" => (Subtype.mk (X (0 : Fin 1)) (isRestricted_X _ (0 : Fin 1)) : T₁)

private noncomputable def evalTateOne (a : K) (ha : ‖a‖ ≤ 1) : T₁ →ₐ[K] K where
  toRingHom := MvPowerSeries.restrictedEval₂ (RingHom.id K) (fun _ : Fin 1 ↦ a)
    (fun _ ↦ le_rfl) (fun _ ↦ ha)
  commutes' := MvPowerSeries.restrictedEval₂_algebraMap _ _ _ _

private noncomputable def tateOnePoint (a : K) (ha : ‖a‖ ≤ 1) : MaximalSpectrum T₁ :=
  isAffinoidAlgebra_self.maximalSpectrumComap (evalTateOne a ha) ⟨⊥, Ideal.bot_isMaximal⟩

private theorem pointNorm_tateOnePoint_X (a : K) (ha : ‖a‖ ≤ 1) :
    pointNorm K (tateOnePoint a ha) X₀ = ‖a‖ := by
  rw [tateOnePoint, isAffinoidAlgebra_self.pointNorm_maximalSpectrumComap]
  have hpt := pointNorm_algebraMap (A := K) (x := ⟨⊥, Ideal.bot_isMaximal⟩) (evalTateOne a ha X₀)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hpt
  exact hpt.trans (congrArg norm (MvPowerSeries.restrictedEval₂_X (RingHom.id K)
    (fun _ : Fin 1 ↦ a) (fun _ ↦ le_rfl) (fun _ ↦ ha) 0))

private theorem irreducibleSpace_maximalSpectrum_of_isJacobsonRing_of_isDomain
    (R : Type*) [CommRing R] [IsDomain R] [IsJacobsonRing R] :
    IrreducibleSpace (MaximalSpectrum R) := by
  have hne_basic (r : R) (hr : r ≠ 0) :
      (MaximalSpectrum.toPrimeSpectrum ⁻¹'
        (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R))).Nonempty := by
    have hnotmem : r ∉ (⊥ : Ideal R).jacobson := by
      rw [← Ideal.radical_eq_jacobson, Ideal.mem_radical_iff]; rintro ⟨n, hn⟩
      rcases eq_or_ne n 0 with rfl | hn0
      · exact one_ne_zero (pow_zero r ▸ Ideal.mem_bot.mp hn)
      · exact hr ((pow_eq_zero_iff hn0).mp (Ideal.mem_bot.mp hn))
    rw [Ideal.jacobson, Submodule.mem_sInf] at hnotmem; push Not at hnotmem
    obtain ⟨𝔪, ⟨_, h𝔪⟩, hr𝔪⟩ := hnotmem; exact ⟨⟨𝔪, h𝔪⟩, hr𝔪⟩
  have hbasis := isTopologicalBasis_zariski_basicOpen R
  obtain ⟨x₀, -⟩ := hne_basic 1 one_ne_zero
  refine @IrreducibleSpace.mk _ _ ⟨fun U V hU hV ⟨x, _, hxU⟩ ⟨y, _, hyV⟩ ↦ ?_⟩ ⟨x₀⟩
  obtain ⟨_, ⟨f, rfl⟩, hxf, hfU⟩ := hbasis.isOpen_iff.mp hU x hxU
  obtain ⟨_, ⟨g, rfl⟩, hyg, hgV⟩ := hbasis.isOpen_iff.mp hV y hyV
  obtain ⟨z, hz⟩ := hne_basic (f * g)
    (mul_ne_zero (fun h0 ↦ hxf (by simp [h0])) (fun h0 ↦ hyg (by simp [h0])))
  exact ⟨z, Set.mem_univ z, hfU fun h ↦ hz (z.asIdeal.mul_mem_right g h),
    hgV fun h ↦ hz (z.asIdeal.mul_mem_left f h)⟩

variable (K) in
/-- The classical maximal spectrum $\mathrm{Sp}(K\langle X_0\rangle)$ is nonempty. -/
theorem nonempty_maximalSpectrum_tateOne : Nonempty (MaximalSpectrum T₁) :=
  ⟨tateOnePoint (0 : K) (by simp)⟩

variable (K) in
/-- **Zariski irreducibility of $\mathrm{Sp}(K\langle X_0\rangle)$.** -/
theorem irreducibleSpace_maximalSpectrum_tateOne : IrreducibleSpace (MaximalSpectrum T₁) :=
  irreducibleSpace_maximalSpectrum_of_isJacobsonRing_of_isDomain _

variable (K) in
/-- With respect to the Zariski topology, $\mathrm{Sp}(K\langle X_0\rangle)$ is connected. -/
theorem connectedSpace_maximalSpectrum_tateOne : ConnectedSpace (MaximalSpectrum T₁) := by
  have _ := irreducibleSpace_maximalSpectrum_tateOne K; infer_instance

variable (K) in
/-- **Canonical disconnectedness of $\mathrm{Sp}(K\langle X_0\rangle)$** ($\tau_{\mathrm{rat}}$). -/
theorem not_connectedSpace_rationalCanonicalTopology_tateOne :
    ¬ @ConnectedSpace (MaximalSpectrum T₁) (rationalCanonicalTopology K T₁) := by
  let _ : TopologicalSpace (MaximalSpectrum T₁) := rationalCanonicalTopology K T₁
  intro hconn; obtain ⟨c, hc₀, hc₁⟩ := NormedField.exists_norm_lt_one K
  let U : AffinoidSubdomain K T₁ := laurentLe (algebraMap K T₁ c⁻¹ * X₀)
  have hclopen : IsClopen (U : Set (MaximalSpectrum T₁)) := by
    have heq : (U : Set (MaximalSpectrum T₁)) =
        weierstrassDomain K (fun _ : Fin 1 ↦ algebraMap K T₁ c⁻¹ * X₀) := by ext x; simp [U]
    exact heq ▸ isClopen_rationalCanonicalTopology_of_isWeierstrassDomain
      (isWeierstrassDomain_weierstrassDomain _)
  rcases isClopen_iff.mp hclopen with hbot | htop
  · exact (bot_lt_laurentLe_tate_scaledX (K := K) c).ne'
      (SetLike.coe_injective (hbot.trans coe_bot.symm))
  · exact (laurentLe_tate_scaledX_lt_top hc₀ hc₁).ne
      (SetLike.coe_injective (htop.trans coe_top.symm))

variable (K) in
/-- **Canonical disconnectedness of $\mathrm{Sp}(K\langle X_0\rangle)$** (`canonicalTopology`). -/
theorem not_connectedSpace_canonicalTopology_tateOne :
    ¬ @ConnectedSpace (MaximalSpectrum T₁) (canonicalTopology K T₁) := fun hconn ↦
  not_connectedSpace_rationalCanonicalTopology_tateOne K
    (@Function.Surjective.connectedSpace _ _ (canonicalTopology K T₁) hconn
      (rationalCanonicalTopology K T₁) id Function.surjective_id
      (continuous_id_of_le canonicalTopology_le_rationalCanonicalTopology))

variable (K) in
/-- **Strict Zariski refinement for `rationalCanonicalTopology` on $K\langle X_0\rangle$.** -/
theorem rationalCanonicalTopology_lt_zariski_tateOne :
    rationalCanonicalTopology K T₁ < (inferInstance : TopologicalSpace (MaximalSpectrum T₁)) :=
  lt_of_le_of_ne rationalCanonicalTopology_le_zariski fun heq ↦
    not_connectedSpace_rationalCanonicalTopology_tateOne K
      (heq ▸ connectedSpace_maximalSpectrum_tateOne K)

variable (K) in
/-- **Strict Zariski refinement for `canonicalTopology` on $K\langle X_0\rangle$.** -/
theorem canonicalTopology_lt_zariski_tateOne :
    canonicalTopology K T₁ < (inferInstance : TopologicalSpace (MaximalSpectrum T₁)) :=
  canonicalTopology_le_rationalCanonicalTopology.trans_lt
    (rationalCanonicalTopology_lt_zariski_tateOne K)

/-- **Countable Weierstrass exhaustion of the open unit disc**: for $0 < \|c\| < 1$,
$\mathbb{D}^-_K = \bigcup_{m \in \mathbb{N}} U_{\le}(c^{-1} X_0^{m+1})$. -/
theorem openUnitDisc_eq_iUnion_laurentLe {c : K} (hc₀ : 0 < ‖c‖) (hc₁ : ‖c‖ < 1) :
    openUnitDisc K =
      ⋃ m : ℕ, ((laurentLe (c⁻¹ • X₀ ^ (m + 1)) : AffinoidSubdomain K T₁) : Set _) := by
  ext x; simp only [mem_openUnitDisc, Set.mem_iUnion, SetLike.mem_coe, mem_laurentLe,
    MaximalSpectrum.pointNorm_smul, MaximalSpectrum.pointNorm_pow, norm_inv]
  refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc₀ hx
    exact ⟨n, (inv_mul_le_iff₀ hc₀).mpr <| (mul_one ‖c‖).symm ▸
      (pow_le_pow_of_le_one (pointNorm_nonneg X₀) hx.le (Nat.le_succ n)).trans hn.le⟩
  · rw [inv_mul_le_iff₀ hc₀, mul_one] at hm
    by_contra! hge; exact (hm.trans_lt hc₁).not_ge (one_le_pow₀ hge)

variable (K) in
/-- The open unit disc $\mathbb{D}^-_K$ is nonempty. -/
theorem nonempty_openUnitDisc : (openUnitDisc K).Nonempty :=
  ⟨tateOnePoint (0 : K) (by simp), by
    rw [mem_openUnitDisc, pointNorm_tateOnePoint_X, norm_zero]; exact zero_lt_one⟩

variable (K) in
/-- The open unit disc $\mathbb{D}^-_K$ is a proper subset of $\mathrm{Sp}(K\langle X_0\rangle)$. -/
theorem openUnitDisc_ne_univ : openUnitDisc K ≠ Set.univ := fun h ↦ by
  have hmem : tateOnePoint (1 : K) (by simp) ∈ openUnitDisc K := h ▸ Set.mem_univ _
  rw [mem_openUnitDisc, pointNorm_tateOnePoint_X, norm_one] at hmem; exact lt_irrefl _ hmem

variable (K) in
/-- The open unit disc $\mathbb{D}^-_K$ is open in `rationalCanonicalTopology`. -/
theorem isOpen_rationalCanonicalTopology_openUnitDisc :
    IsOpen[rationalCanonicalTopology K T₁] (openUnitDisc K) :=
  isOpen_rationalCanonicalTopology_pointNorm_lt X₀ 1

variable (K) in
/-- The open unit disc $\mathbb{D}^-_K$ is open in `canonicalTopology`. -/
theorem isOpen_canonicalTopology_openUnitDisc :
    IsOpen[canonicalTopology K T₁] (openUnitDisc K) :=
  isOpen_canonicalTopology_pointNorm_lt X₀ 1

/-- **The open unit disc $\mathbb{D}^-_K$ is not an affinoid subdomain.** -/
theorem not_isAffinoidSubdomainMap_openUnitDisc {B : Type v} [CommRing B] [Algebra K B]
    (φ : T₁ →ₐ[K] B) : ¬ IsAffinoidSubdomainMap φ (openUnitDisc K) := by
  intro hφ; have hB := hφ.isAffinoidAlgebra
  obtain ⟨x₀, hx₀⟩ := nonempty_openUnitDisc K
  obtain ⟨y_zero, -⟩ := (hφ.range_maximalSpectrumComap isAffinoidAlgebra_tate).symm ▸ hx₀
  have : Nontrivial B := ⟨⟨0, 1, fun h01 ↦ y_zero.isMaximal.ne_top
    ((Ideal.eq_top_iff_one _).mpr (h01 ▸ y_zero.asIdeal.zero_mem))⟩⟩
  obtain ⟨y₀, hy₀⟩ := hB.exists_pointNorm_eq_supSeminorm (φ X₀)
  have hr_lt : supSeminorm K (φ X₀) < 1 := by
    rw [← hy₀, ← hB.pointNorm_maximalSpectrumComap φ y₀ X₀]
    exact hφ.range_maximalSpectrumComap_subset ⟨y₀, rfl⟩
  obtain ⟨c, hc₀, hc₁⟩ := NormedField.exists_norm_lt_one K
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hc₀ hr_lt
  have hrk : supSeminorm K (φ X₀) ^ (m + 1) < ‖c‖ :=
    (pow_le_pow_of_le_one (supSeminorm_nonneg (φ X₀)) hr_lt.le (Nat.le_succ m)).trans_lt hm
  obtain ⟨E, _, _, hE, ψ, hpow⟩ :=
    exists_affinoid_field_root_map hc₁ (k := m + 1) (Nat.succ_le_succ (Nat.zero_le m))
  have hψ_range : Set.range (hE.maximalSpectrumComap ψ) ⊆ openUnitDisc K := by
    rintro _ ⟨𝔫, rfl⟩; rw [mem_openUnitDisc]
    by_contra! hge; linarith [one_le_pow₀ (n := m + 1) hge, hpow 𝔫]
  let χ : B →ₐ[K] E := hφ.lift hE ψ hψ_range
  let 𝔫₀ : MaximalSpectrum E := ⟨⊥, Ideal.bot_isMaximal⟩
  have hχ_le : pointNorm K (hE.maximalSpectrumComap ψ 𝔫₀) X₀ ≤ supSeminorm K (φ X₀) := by
    rw [hE.pointNorm_maximalSpectrumComap, ← hφ.lift_apply hE ψ hψ_range X₀,
      ← hE.pointNorm_maximalSpectrumComap χ 𝔫₀ (φ X₀)]
    exact hB.pointNorm_le_supSeminorm _ (φ X₀)
  exact hrk.not_ge ((hpow 𝔫₀).symm.trans_le (pow_le_pow_left₀ (pointNorm_nonneg X₀) hχ_le (m + 1)))

variable (K) in
/-- **The open unit disc $\mathbb{D}^-_K$ is not a rational domain.** -/
theorem not_isRationalDomain_openUnitDisc : ¬ IsRationalDomain K (openUnitDisc K) := by
  intro hrat; obtain ⟨m, g, f, hspan, hU⟩ := isRationalDomain_iff.mp hrat
  exact not_isAffinoidSubdomainMap_openUnitDisc _
    (hU ▸ coe_rational (K := K) g f hspan ▸ (rational (K := K) g f hspan).isAffinoidSubdomainMap)

/-- **Set-theoretic covering by $\mathcal{C}_c$**: for $0 < \|c\| < 1$,
`boundaryExhaustionCover c` covers $\mathrm{Sp}(K\langle X_0\rangle)$. -/
theorem biUnion_boundaryExhaustionCover_eq_univ {c : K} (hc₀ : 0 < ‖c‖) (hc₁ : ‖c‖ < 1) :
    (⋃ U ∈ boundaryExhaustionCover c, (U : Set (MaximalSpectrum T₁))) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  rcases ((isAffinoidAlgebra_tate.pointNorm_le_norm x X₀).trans_eq (norm_X 0)).lt_or_eq with
    hlt | heq
  · have hxD : x ∈ openUnitDisc K := hlt
    rw [openUnitDisc_eq_iUnion_laurentLe hc₀ hc₁, Set.mem_iUnion] at hxD
    obtain ⟨m, hm⟩ := hxD; exact ⟨_, mem_boundaryExhaustionCover.mpr (Or.inl ⟨m, rfl⟩), hm⟩
  · exact ⟨laurentEq X₀, mem_boundaryExhaustionCover.mpr (Or.inr rfl), mem_laurentEq.mpr heq⟩

/-- **No finite set-theoretic refinement for $\mathcal{C}_c$**: for $0 < \|c\| < 1$, no finite
family $R$ of subsets each contained in some member of `boundaryExhaustionCover c` covers
$\mathrm{Sp}(K\langle X_0\rangle)$. -/
theorem not_exists_finite_refinement_boundaryExhaustionCover {c : K} (hc₀ : 0 < ‖c‖)
    (hc₁ : ‖c‖ < 1) :
    ¬ ∃ R : Set (Set (MaximalSpectrum T₁)), R.Finite ∧ ⋃₀ R = Set.univ ∧
        ∀ W ∈ R, ∃ U ∈ boundaryExhaustionCover c, W ⊆ (U : Set _) := by
  classical
  rintro ⟨R, hR_fin, hR_union, hR_ref⟩
  choose U hU_mem hWU using fun W : R ↦ hR_ref W.1 W.2
  let idx (W : R) : ℕ :=
    if h : ∃ m : ℕ, laurentLe (c⁻¹ • X₀ ^ (m + 1)) = U W then Nat.find h else 0
  let _ : Fintype R := hR_fin.fintype
  let M : ℕ := Finset.univ.sup idx
  obtain ⟨x, hx_pow⟩ := exists_point_pointNorm_X_pow_eq hc₁ (show 1 ≤ M + 2 by omega)
  have hx_lt_one : pointNorm K x X₀ < 1 := by
    by_contra! hge; linarith [one_le_pow₀ (n := M + 2) hge]
  have hx_pos : 0 < pointNorm K x X₀ := by
    by_contra! hle
    rw [le_antisymm hle (pointNorm_nonneg X₀), zero_pow (by omega)] at hx_pow; exact hc₀.ne hx_pow
  obtain ⟨W₀, hW₀R, hxW₀⟩ := show x ∈ ⋃₀ R from hR_union ▸ Set.mem_univ x
  let w₀ : R := ⟨W₀, hW₀R⟩
  have hxU : x ∈ (U w₀ : Set (MaximalSpectrum T₁)) := hWU w₀ hxW₀
  rcases (mem_boundaryExhaustionCover (c := c)).mp (hU_mem w₀) with hex | hEq
  · have hm_eq : laurentLe (c⁻¹ • X₀ ^ (idx w₀ + 1)) = U w₀ := by
      rw [show idx w₀ = Nat.find hex from dite_eq_left hex]; exact Nat.find_spec hex
    have hm_lt : idx w₀ + 1 < M + 2 :=
      Nat.succ_lt_succ (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ w₀)))
    rw [← hm_eq, SetLike.mem_coe, mem_laurentLe, MaximalSpectrum.pointNorm_smul,
      MaximalSpectrum.pointNorm_pow, norm_inv, inv_mul_le_iff₀ hc₀, mul_one] at hxU
    exact (hx_pow ▸ pow_lt_pow_right_of_lt_one₀ hx_pos hx_lt_one hm_lt).not_ge hxU
  · rw [hEq, SetLike.mem_coe, mem_laurentEq] at hxU; exact hx_lt_one.ne hxU

/-- **No finite subcover of $\mathcal{C}_c$**: for $0 < \|c\| < 1$, no finite subset
$F \subseteq \mathcal{C}_c$ covers $\mathrm{Sp}(K\langle X_0\rangle)$. -/
theorem not_exists_finite_subcover_boundaryExhaustionCover {c : K} (hc₀ : 0 < ‖c‖)
    (hc₁ : ‖c‖ < 1) :
    ¬ ∃ F ⊆ boundaryExhaustionCover c,
        F.Finite ∧ (⋃ U ∈ F, (U : Set (MaximalSpectrum T₁))) = Set.univ := by
  rintro ⟨F, hF_sub, hF_fin, hF_union⟩
  refine not_exists_finite_refinement_boundaryExhaustionCover hc₀ hc₁
    ⟨(fun U : AffinoidSubdomain K T₁ ↦ (U : Set _)) '' F, hF_fin.image _,
      by rwa [Set.sUnion_image], ?_⟩
  rintro _ ⟨U, hUF, rfl⟩; exact ⟨U, hF_sub hUF, Set.Subset.rfl⟩

/-- **Non-admissibility of $\mathcal{C}_c$ in `weakGTopology`.** -/
theorem not_weakGTopology_covers_boundaryExhaustionCover {c : K} (hc₀ : 0 < ‖c‖) (hc₁ : ‖c‖ < 1) :
    ¬ (weakGTopology (K := K) (A := T₁)).Covers ⊤ (boundaryExhaustionCover c) := by
  rw [weakGTopology_covers_iff]; rintro ⟨_, F, hF_sub, hF_fin, hF_union⟩
  exact not_exists_finite_subcover_boundaryExhaustionCover hc₀ hc₁
    ⟨F, hF_sub, hF_fin, by simpa only [Set.sUnion_image, coe_top] using hF_union⟩

/-- **Non-admissibility of $\mathcal{C}_c$ in `weakGTopology.finestSlightlyFiner`.** -/
theorem not_finestSlightlyFiner_weakGTopology_covers_boundaryExhaustionCover
    {c : K} (hc₀ : 0 < ‖c‖) (hc₁ : ‖c‖ < 1) :
    ¬ (weakGTopology (K := K) (A := T₁)).finestSlightlyFiner.Covers ⊤
        (GTopology.toGeneratedOpens (setEmbedding (K := K) (A := T₁)) ''
          boundaryExhaustionCover c) := by
  intro hcov; rw [GTopology.finestSlightlyFiner_covers_iff] at hcov
  obtain ⟨R, hR_cov, hR_ref⟩ := hcov.2 ⊤ (by simp)
  obtain ⟨_, F, hFR, hF_fin, hF_union⟩ := weakGTopology_covers_iff.mp hR_cov
  refine not_exists_finite_refinement_boundaryExhaustionCover hc₀ hc₁
    ⟨(fun W : AffinoidSubdomain K T₁ ↦ (W : Set _)) '' F, hF_fin.image _,
      by simpa only [coe_top] using hF_union, ?_⟩
  rintro _ ⟨W, hWF, rfl⟩; obtain ⟨_, ⟨U, hU_mem, rfl⟩, hWW'⟩ := hR_ref W (hFR hWF)
  rw [GTopology.coe_toGeneratedOpens, setEmbedding_apply, setEmbedding_apply] at hWW'
  exact ⟨U, hU_mem, hWW'⟩

variable (K) in
/-- **Van der Put–Schneider non-conservativity of classical points on the weak affinoid site.** -/
theorem not_isConservativeFamilyOfPoints_weakGTopology_tateOne :
    ¬ CategoryTheory.ObjectProperty.IsConservativeFamilyOfPoints
        (PaperLib.GTopology.classicalPoints (weakGTopology (K := K) (A := T₁))) := by
  intro hcons; obtain ⟨c, hc₀, hc₁⟩ := NormedField.exists_norm_lt_one K
  have hcov : ⋃₀ (setEmbedding (K := K) '' boundaryExhaustionCover c) =
      setEmbedding (K := K) (⊤ : AffinoidSubdomain K T₁) := by
    simpa only [Set.sUnion_image, setEmbedding_apply, coe_top] using
      biUnion_boundaryExhaustionCover_eq_univ hc₀ hc₁
  obtain ⟨R, hR_cov, hR_ref⟩ :=
    (PaperLib.GTopology.isConservativeFamilyOfPoints_classicalPoints_iff _).mp hcons ⊤
      (boundaryExhaustionCover c) (fun _ _ ↦ le_top) hcov
  obtain ⟨_, F, hFR, hF_fin, hF_union⟩ := weakGTopology_covers_iff.mp hR_cov
  refine not_exists_finite_refinement_boundaryExhaustionCover hc₀ hc₁
    ⟨(fun W : AffinoidSubdomain K T₁ ↦ (W : Set _)) '' F, hF_fin.image _,
      by simpa only [coe_top] using hF_union, ?_⟩
  rintro _ ⟨W, hWF, rfl⟩; obtain ⟨U, hU_mem, hWU⟩ := hR_ref W (hFR hWF)
  exact ⟨U, hU_mem, SetLike.coe_subset_coe.mpr hWU⟩

variable (K) in
/-- **Van der Put–Schneider non-conservativity of classical points on the strong affinoid site.** -/
theorem not_isConservativeFamilyOfPoints_finestSlightlyFiner_weakGTopology_tateOne :
    ¬ CategoryTheory.ObjectProperty.IsConservativeFamilyOfPoints
        (PaperLib.GTopology.classicalPoints
          (weakGTopology (K := K) (A := T₁)).finestSlightlyFiner) := by
  let ι := setEmbedding (K := K) (A := T₁)
  let G := weakGTopology (K := K) (A := T₁)
  intro hcons; obtain ⟨c, hc₀, hc₁⟩ := NormedField.exists_norm_lt_one K
  let S := GTopology.toGeneratedOpens ι '' boundaryExhaustionCover c
  have hcov : ⋃₀ (GTopology.generatedOpensEmbedding ι '' S) =
      GTopology.generatedOpensEmbedding ι ⊤ := by
    have h1 : ⋃₀ (GTopology.generatedOpensEmbedding ι '' S) =
        ⋃ U ∈ boundaryExhaustionCover c, (U : Set (MaximalSpectrum T₁)) := by
      ext x; simp only [S, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and,
        GTopology.generatedOpensEmbedding_apply, GTopology.coe_toGeneratedOpens, ι,
        setEmbedding_apply, Set.mem_iUnion, exists_prop]
    rw [h1, biUnion_boundaryExhaustionCover_eq_univ hc₀ hc₁,
      GTopology.generatedOpensEmbedding_apply]; rfl
  obtain ⟨R, hR_cov, hR_ref⟩ :=
    (PaperLib.GTopology.isConservativeFamilyOfPoints_classicalPoints_iff _).mp hcons ⊤ S
      (fun _ _ ↦ le_top) hcov
  exact not_finestSlightlyFiner_weakGTopology_covers_boundaryExhaustionCover hc₀ hc₁
    (G.saturated_finestSlightlyFiner.covers_of_refinement hcov hR_cov hR_ref)

end TateOneTheorems

end AffinoidSubdomain

end TauCeti
