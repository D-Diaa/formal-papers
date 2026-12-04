module

public import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.Group
public import PaperLib.GroupTheory.BoundedCohomology.Quasimorphism
public import PaperLib.GroupTheory.Commutator.CommutatorLength
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Quasimorphisms, Homogenization, Degree-Two Exactness, and Free-Group Winding

On a group $G$, a map $\varphi \colon G \to \mathbb{R}$ is a quasimorphism if its defect
$D(\varphi) = \sup_{g, h \in G} |\varphi(gh) - \varphi(g) - \varphi(h)|$ is finite, and
homogeneous if $\varphi(g^m) = m \varphi(g)$ ($m \in \mathbb{Z}$). Using the canonical
homogenization $\overline{\varphi}(g) = \lim_n \varphi(g^n)/n$ (`Group.homogenizeQuasimorphism`)
and submodule `Group.homogeneousQuasimorphismSubmodule G`, homogenization splits
$\mathrm{QM}_h(G) \hookrightarrow \mathrm{QM}(G)$ with kernel $\ell^\infty(G, \mathbb{R})$. In
degree two, $\beta_G(\varphi) = [\delta^1 \varphi]_b$ fits into the exact sequence
$\mathrm{Hom}(G, \mathbb{R}) \hookrightarrow \mathrm{QM}_h(G) \to H_b^2(G; \mathbb{R}) \to
H^2(G; \mathbb{R})$ with $\frac{1}{2} D(\varphi) \le \|\beta_G(\varphi)\|_\infty \le D(\varphi)$,
while on $[G, G]$ commutator length stabilizes to $\mathrm{scl}(g) = \inf_{m \ge 1}
\mathrm{cl}(g^m)/m$ obeying Culler's cube identity ($\mathrm{scl}([a, b]) \le 2/3$) and
$|\varphi(g)| \le 2 D(\varphi)\,\mathrm{scl}(g)$. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Group.boundedFunctionSubmodule`: the $\mathbb{R}$-submodule
  $\ell^\infty(G, \mathbb{R}) \subseteq \mathrm{QM}(G)$.
- `PaperLib.Group.coboundaryTwoCochain`, `PaperLib.Group.quasimorphismToBoundedH2`: the
  $2$-cocycle $\delta^1 \varphi$ and connecting homomorphism $\beta_G \colon \mathrm{QM}_h(G) \to
  H_b^2(G; \mathbb{R})$.
- `PaperLib.Group.intFloorQuasimorphism`: non-homogeneous quasimorphism witness
  $n \mapsto \lfloor n/2 \rfloor$ on `Multiplicative ℤ`.
- `PaperLib.FreeGroup.compassRes`, `PaperLib.FreeGroup.quarterStep`,
  `PaperLib.FreeGroup.wordTurns`: compass residues in `ZMod 4`, signed quarter-turn steps, and
  word turn counts.
- `PaperLib.FreeGroup.quarterTurnQuasimorphism`, `PaperLib.FreeGroup.windingQuasimorphism`:
  the quarter-turn compass quasimorphism on `FreeGroup (Fin 2)` and its homogenization satisfying
  `Group.IsHomogeneousQuasimorphism`.

## Main results

- `PaperLib.Group.IsQuasimorphism.bddAbove_defect_range`, `PaperLib.Group.quasimorphismDefect_le`,
  `PaperLib.Group.quasimorphismDefect_zero`, `PaperLib.Group.IsQuasimorphism.zero`,
  `PaperLib.Group.mem_boundedFunctionSubmodule_iff`,
  `PaperLib.Group.homogeneousQuasimorphismSubmodule_le_quasimorphismSubmodule`: defect bounds,
  zero quasimorphism, and submodule characterizations.
- `PaperLib.Group.homogenizeLinearMap_comp_inclusion`, `PaperLib.Group.ker_homogenizeLinearMap`,
  `PaperLib.Group.tendsto_quasimorphism_pow_div_atTop`,
  `PaperLib.Group.IsHomogeneousQuasimorphism.eq_zero_of_zpow_eq_one`: Fekete convergence to the
  infimum limit, linear splitting of homogenization over $\ell^\infty(G, \mathbb{R})$, and
  torsion vanishing.
- `PaperLib.Group.le_stableCommutatorLength_iff`, `PaperLib.Group.tendsto_commutatorLength_div`,
  `PaperLib.Group.culler_commutator_cube_eq`,
  `PaperLib.Group.commutatorLength_commutatorElement_cube_le`,
  `PaperLib.Group.stableCommutatorLength_commutatorElement_le`,
  `PaperLib.Group.abs_apply_le_two_mul_defect_mul_scl`,
  `PaperLib.Group.IsHomogeneousQuasimorphism.abs_apply_le_of_isCommutatorProduct`,
  `PaperLib.Group.IsHomogeneousQuasimorphism.abs_apply_le_two_mul_commutatorLength`,
  `Group.IsHomogeneousQuasimorphism.apply_mem_commutator_eq_zero_of_quasimorphismDefect_eq_zero`:
  Culler's commutator-cube identity ($\mathrm{scl}([a, b]) \le 2/3$) and Bavard's upper bounds.
- `PaperLib.Group.coboundaryTwoCochain_apply`, `PaperLib.Group.coboundaryTwoCochain_eq_d`,
  `PaperLib.Group.isBoundedInhomogeneousCochain_coboundaryTwoCochain`,
  `PaperLib.Group.supSeminorm_coboundaryTwoCochain`, `PaperLib.Group.d_coboundaryTwoCochain`,
  `PaperLib.Group.quasimorphismToBoundedH2_apply`,
  `PaperLib.Group.quasimorphismToBoundedH2_eq_zero_iff`,
  `PaperLib.Group.range_quasimorphismToBoundedH2`,
  `PaperLib.Group.seminorm_quasimorphismToBoundedH2_le`,
  `PaperLib.Group.quasimorphismDefect_le_two_mul_seminorm`,
  `PaperLib.Group.seminorm_quasimorphismToBoundedH2_pos_iff`,
  `PaperLib.Group.IsHomogeneousQuasimorphism.map_mul_of_isZero_boundedH2`,
  `PaperLib.Group.IsHomogeneousQuasimorphism.apply_commutator_eq_zero_of_isZero_boundedH2`:
  coboundary properties, exact sequence, Gromov-norm comparison, and vanishing-cohomology rigidity
  in degree two.
- `PaperLib.Group.intFloorQuasimorphism_apply`,
  `PaperLib.Group.isQuasimorphism_intFloorQuasimorphism`: defect-$1$ non-homogeneous witness on
  `Multiplicative ℤ`.
- `PaperLib.FreeGroup.quarterTurnQuasimorphism_def`,
  `PaperLib.FreeGroup.quarterTurnQuasimorphism_inv`,
  `PaperLib.FreeGroup.isQuasimorphism_quarterTurnQuasimorphism`,
  `PaperLib.FreeGroup.quasimorphismDefect_quarterTurnQuasimorphism_le`,
  `PaperLib.FreeGroup.windingQuasimorphism_def`,
  `PaperLib.FreeGroup.isHomogeneousQuasimorphism_windingQuasimorphism`,
  `PaperLib.FreeGroup.exists_int_windingQuasimorphism_eq`,
  `PaperLib.FreeGroup.windingQuasimorphism_of`,
  `PaperLib.FreeGroup.windingQuasimorphism_commutator_gen`,
  `PaperLib.FreeGroup.quasimorphismDefect_windingQuasimorphism`: quarter-turn defect bound,
  $4\mathbb{Z}$-quantization, and exact evaluation $\Phi([a, b]) = 4$ and $D(\Phi) = 4$ on
  `FreeGroup (Fin 2)`.

## References

- C. Bavard, *Longueur stable des commutateurs*, Enseign. Math. (2) **37** (1991), 109–150.
- R. Brooks, *Some remarks on bounded cohomology*, in *Riemann Surfaces and Related Topics*,
  Ann. of Math. Stud. **97**, Princeton Univ. Press (1981), 53–63,
  `doi:10.1515/9781400881550-006`.
- M. Culler, *Using surfaces to solve equations in free groups*, Topology **20** (1981), no. 2,
  133–145, `doi:10.1016/0040-9383(81)90033-1`.
- D. Calegari, *Stable commutator length is rational in free groups*, J. Amer. Math. Soc. **22**
  (2009), 941–961, `doi:10.1090/s0894-0347-09-00634-1`.
- D. Calegari and K. Fujiwara, *Stable commutator length in word-hyperbolic groups*,
  Groups Geom. Dyn. **4** (2010), 59–90, `doi:10.4171/ggd/75`.
- R. Frigerio, *Bounded Cohomology of Discrete Groups*, Math. Surveys Monogr. **227**, AMS (2017),
  `doi:10.1090/surv/227`.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer (1999),
  `doi:10.1007/978-3-662-12494-9`.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Springer (1996),
  `doi:10.1007/978-1-4419-8594-1`.
-/

public section
noncomputable section

namespace PaperLib.Group

open _root_.Group CategoryTheory Filter Set Topology commutatorElement

section Defs
variable {G : Type*} [Group G]

/-- The set of defect values $|\varphi(gh) - \varphi(g) - \varphi(h)|$ of a quasimorphism is
bounded above. -/
lemma IsQuasimorphism.bddAbove_defect_range {φ : G → ℝ} (hφ : IsQuasimorphism φ) :
    BddAbove (Set.range fun p : G × G ↦ |φ (p.1 * p.2) - φ p.1 - φ p.2|) := by
  obtain ⟨C, _, hC⟩ := isQuasimorphism_iff.mp hφ
  exact ⟨C, by rintro _ ⟨⟨g, h⟩, rfl⟩; exact hC g h⟩

/-- A uniform bound $|\varphi(gh) - \varphi(g) - \varphi(h)| \le C$ implies $D(\varphi) \le C$. -/
lemma quasimorphismDefect_le {φ : G → ℝ} {C : ℝ}
    (hC : ∀ g h : G, |φ (g * h) - φ g - φ h| ≤ C) : quasimorphismDefect φ ≤ C :=
  (quasimorphismDefect_le_iff
    (isQuasimorphism_iff.mpr ⟨C, (abs_nonneg _).trans (hC 1 1), hC⟩)).mpr hC

/-- The zero function on $G$ has quasimorphism defect $0$. -/
@[simp, grind =] lemma quasimorphismDefect_zero : quasimorphismDefect (0 : G → ℝ) = 0 :=
  le_antisymm (quasimorphismDefect_le fun _ _ ↦ by simp) (quasimorphismDefect_nonneg 0)

/-- The zero function on $G$ is a quasimorphism. -/
lemma IsQuasimorphism.zero : IsQuasimorphism (0 : G → ℝ) :=
  isQuasimorphism_iff.mpr ⟨0, le_rfl, fun _ _ ↦ by simp⟩

variable (G) in
/-- The subspace $\ell^\infty(G, \mathbb{R}) \subseteq \mathrm{QM}(G)$ of bounded functions. -/
def boundedFunctionSubmodule : Submodule ℝ (quasimorphismSubmodule G) where
  carrier := {φ | ∃ B : ℝ, 0 ≤ B ∧ ∀ g : G, |φ.1 g| ≤ B}
  zero_mem' := ⟨0, le_rfl, fun _ ↦ by simp⟩
  add_mem' := by
    rintro φ ψ ⟨B₁, hB₁, h₁⟩ ⟨B₂, hB₂, h₂⟩
    exact ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun g ↦ (abs_add_le _ _).trans (add_le_add (h₁ g) (h₂ g))⟩
  smul_mem' := by
    rintro r φ ⟨B, hB, h⟩; refine ⟨|r| * B, mul_nonneg (abs_nonneg r) hB, fun g ↦ ?_⟩
    change |r * φ.1 g| ≤ |r| * B; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h g) (abs_nonneg r)

/-- Membership in `boundedFunctionSubmodule G` means uniform boundedness on $G$. -/
@[grind =] lemma mem_boundedFunctionSubmodule_iff (φ : quasimorphismSubmodule G) :
    φ ∈ boundedFunctionSubmodule G ↔ ∃ B : ℝ, 0 ≤ B ∧ ∀ g : G, |φ.1 g| ≤ B := Iff.rfl

/-- Submodule inclusion $\mathrm{QM}_h(G) \le \mathrm{QM}(G)$. -/
lemma homogeneousQuasimorphismSubmodule_le_quasimorphismSubmodule :
    homogeneousQuasimorphismSubmodule G ≤ quasimorphismSubmodule G := fun _ hf ↦ hf.1

/-- Every homogeneous quasimorphism vanishes on torsion elements ($g^m = 1$, $m \neq 0$). -/
theorem IsHomogeneousQuasimorphism.eq_zero_of_zpow_eq_one {ψ : G → ℝ}
    (hψ : IsHomogeneousQuasimorphism ψ) {g : G} {m : ℤ} (hm : m ≠ 0) (hg : g ^ m = 1) :
    ψ g = 0 := by
  have h := hψ.2 g m
  rw [hg, hψ.2.map_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Int.cast_ne_zero.mpr hm)

/-- Homogenization splits the inclusion $\mathrm{QM}_h(G) \hookrightarrow \mathrm{QM}(G)$. -/
@[simp] theorem homogenizeLinearMap_comp_inclusion :
    (homogenizeLinearMap G).comp
      (Submodule.inclusion
        (homogeneousQuasimorphismSubmodule_le_quasimorphismSubmodule (G := G))) =
      LinearMap.id := by
  ext ψ g
  exact congrFun ψ.2.homogenizeQuasimorphism_eq g

/-- The kernel of `homogenizeLinearMap G` is $\ell^\infty(G, \mathbb{R})$. -/
theorem ker_homogenizeLinearMap :
    LinearMap.ker (homogenizeLinearMap G) = boundedFunctionSubmodule G := by
  ext φ
  rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero, coe_homogenizeLinearMap_apply,
    mem_boundedFunctionSubmodule_iff]
  exact ⟨fun h0 ↦ ⟨quasimorphismDefect φ.1, quasimorphismDefect_nonneg φ.1, fun g ↦ by
      simpa [show homogenizeQuasimorphism φ.1 g = 0 from congrFun h0 g] using
        φ.2.abs_homogenizeQuasimorphism_sub_le g⟩,
    fun ⟨B, _, hB⟩ ↦ ((φ.2.exists_abs_sub_le_iff_eq_homogenizeQuasimorphism
      ⟨IsQuasimorphism.zero, isPowerHomogeneous_iff.mpr fun _ _ ↦ by simp⟩).mp
      ⟨B, fun g ↦ by simpa using hB g⟩).symm⟩

/-- **Fekete convergence for quasimorphisms**: `f (x ^ n) / n` converges to
`sInf ((fun n : ℕ ↦ (f (x ^ n) + D(f)) / n) '' Ici 1)`. -/
theorem tendsto_quasimorphism_pow_div_atTop {f : G → ℝ} (hf : IsQuasimorphism f) (x : G) :
    Tendsto (fun n : ℕ ↦ f (x ^ n) / (n : ℝ)) atTop
      (𝓝 (sInf ((fun n : ℕ ↦ (f (x ^ n) + quasimorphismDefect f) / (n : ℝ)) '' Ici 1))) := by
  let D := quasimorphismDefect f
  have hD : 0 ≤ D := quasimorphismDefect_nonneg f
  let u : ℕ → ℝ := fun n ↦ if n = 0 then |f 1| + D else f (x ^ n) + D
  have hsub : Subadditive u := fun m n ↦ by
    rcases eq_or_ne m 0 with rfl | hm
    · by_cases hn : n = 0 <;> simp [u, hn] <;> linarith [abs_nonneg (f 1)]
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [u, hm]; linarith [abs_nonneg (f 1)]
      · simp only [u, hm, hn, show m + n ≠ 0 by omega, ↓reduceIte]
        have hcob := hf.abs_map_mul_sub_le (x ^ m) (x ^ n)
        rw [← pow_add] at hcob; have := (le_abs_self _).trans hcob; dsimp only [D] at *; linarith
  have hbdd : BddBelow (range fun n : ℕ ↦ u n / (n : ℝ)) := ⟨-(|f x| + D), by
    rintro _ ⟨n, rfl⟩; change -(|f x| + D) ≤ u n / (n : ℝ)
    rcases eq_or_ne n 0 with rfl | hn
    · simp; linarith [abs_nonneg (f x), hD]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hlow := neg_le_of_abs_le
        (hf.isQuasimorphismWith_quasimorphismDefect.abs_map_pow_sub_nsmul_le x hn1)
      rw [Nat.cast_sub hn1, Nat.cast_one] at hlow
      simp only [u, hn, ↓reduceIte, le_div_iff₀ hnR]
      have := mul_le_mul_of_nonneg_left (neg_abs_le (f x)) hnR.le
      dsimp only [D] at *; nlinarith⟩
  have ht_u := hsub.tendsto_lim hbdd
  have hlim_eq : hsub.lim = sInf ((fun n : ℕ ↦ (f (x ^ n) + D) / (n : ℝ)) '' Ici 1) := by
    rw [Subadditive.lim]; congr 1; ext y; simp only [mem_image, mem_Ici]
    exact ⟨fun ⟨n, hn, hy⟩ ↦ ⟨n, hn, by simpa [u, show n ≠ 0 by omega] using hy⟩,
           fun ⟨n, hn, hy⟩ ↦ ⟨n, hn, by simpa [u, show n ≠ 0 by omega] using hy⟩⟩
  rw [hlim_eq] at ht_u
  have ht_diff := ht_u.sub (tendsto_const_nhds (x := D) |>.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at ht_diff
  refine ht_diff.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hn0 : n ≠ 0 := hn.ne'; have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  change u n / (n : ℝ) - D / (n : ℝ) = f (x ^ n) / (n : ℝ)
  simp only [u, hn0, ↓reduceIte]; field_simp; ring

/-- Lower-bound characterization of $\mathrm{scl}(g)$ via the sequence $\mathrm{cl}(g^m) / m$. -/
lemma le_stableCommutatorLength_iff {g : commutator G} {C : ℝ} : C ≤ stableCommutatorLength g ↔
    ∀ m : ℕ, 1 ≤ m → C ≤ (commutatorLength (g ^ m) : ℝ) / (m : ℝ) :=
  ⟨fun h _ hm ↦ h.trans (stableCommutatorLength_le_div g hm), fun h ↦
    ge_of_tendsto (tendsto_commutatorLength_div_atTop g)
      ((eventually_ge_atTop 1).mono fun m hm ↦ h m hm)⟩

/-- **Fekete convergence**: $\mathrm{cl}(g^{m+1}) / (m + 1) \to \mathrm{scl}(g)$. -/
theorem tendsto_commutatorLength_div (g : commutator G) :
    Tendsto (fun m : ℕ ↦ (commutatorLength (g ^ (m + 1)) : ℝ) / (m + 1 : ℝ)) atTop
      (𝓝 (stableCommutatorLength g)) := by
  simpa [Nat.cast_add, Nat.cast_one] using
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_commutatorLength_div_atTop g)

/-- **Culler's identity**: $[a, b]^3 = [a, b a^{-1} b^{-1} a b] [b a^{-2} b^{-1}, b a b^{-2}]$. -/
theorem culler_commutator_cube_eq (a b : G) :
    ⁅a, b⁆ ^ 3 = ⁅a, b * a⁻¹ * b⁻¹ * a * b⁆ * ⁅b * a⁻¹ ^ 2 * b⁻¹, b * a * b⁻¹ ^ 2⁆ := by
  simp only [commutatorElement_def, pow_succ, pow_zero, one_mul]; group

/-- By Culler's identity, $\mathrm{cl}([a, b]^3) \le 2$ for all $a, b \in G$. -/
theorem commutatorLength_commutatorElement_cube_le (a b : G) :
    commutatorLength (⟨⁅a, b⁆, Subgroup.commutator_mem_commutator trivial trivial⟩ ^ 3) ≤ 2 :=
  commutatorLength_le_of_isCommutatorProduct
    (isCommutatorProduct_iff.mpr
      ⟨[(a, b * a⁻¹ * b⁻¹ * a * b), (b * a⁻¹ ^ 2 * b⁻¹, b * a * b⁻¹ ^ 2)], rfl,
        by simpa using (culler_commutator_cube_eq a b).symm⟩)

/-- Universal upper bound $\mathrm{scl}([a, b]) \le 2 / 3$ for every commutator $[a, b]$. -/
theorem stableCommutatorLength_commutatorElement_le (a b : G) :
    stableCommutatorLength ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator trivial trivial⟩ ≤
      2 / 3 := by
  refine (stableCommutatorLength_le_div _ (by norm_num : 1 ≤ 3)).trans ?_
  have hle : (commutatorLength
      (⟨⁅a, b⁆, Subgroup.commutator_mem_commutator trivial trivial⟩ ^ 3) : ℝ) ≤ 2 := by
    exact_mod_cast commutatorLength_commutatorElement_cube_le a b
  linarith

private lemma abs_apply_commutator_list_prod_sharp_le {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) :
    ∀ l : List (G × G), 1 ≤ l.length →
      |φ ((l.map fun p ↦ ⁅p.1, p.2⁆).prod)| ≤ (2 * (l.length : ℝ) - 1) * quasimorphismDefect φ
  | [], hl => by simp at hl
  | (a, b) :: tl, _ => by
    rcases tl with _ | ⟨q, rest⟩
    · simp only [List.length_singleton, Nat.cast_one, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      linarith [hφ.abs_map_commutatorElement_le a b]
    · have ih := abs_apply_commutator_list_prod_sharp_le hφ (q :: rest) (by simp)
      set tail := ((q :: rest).map fun r ↦ ⁅r.1, r.2⁆).prod
      change |φ (⁅a, b⁆ * tail)| ≤ _
      have hcob := hφ.1.abs_map_mul_sub_le ⁅a, b⁆ tail
      have hcomm := hφ.abs_map_commutatorElement_le a b
      have htri : |φ (⁅a, b⁆ * tail)| ≤
          |φ (⁅a, b⁆ * tail) - φ ⁅a, b⁆ - φ tail| + |φ ⁅a, b⁆| + |φ tail| := by
        conv_lhs => rw [show φ (⁅a, b⁆ * tail) =
          (φ (⁅a, b⁆ * tail) - φ ⁅a, b⁆ - φ tail) + φ ⁅a, b⁆ + φ tail by ring]
        exact (abs_add_le _ _).trans
          (by linarith [abs_add_le (φ (⁅a, b⁆ * tail) - φ ⁅a, b⁆ - φ tail) (φ ⁅a, b⁆)])
      rw [show (((a, b) :: q :: rest).length : ℝ) = ((q :: rest).length : ℝ) + 1 by simp]
      linarith

private lemma abs_apply_commutator_list_prod_le {φ : G → ℝ} (hφ : IsHomogeneousQuasimorphism φ) :
    ∀ l : List (G × G), |φ ((l.map fun p ↦ ⁅p.1, p.2⁆).prod)| ≤
      2 * quasimorphismDefect φ * (l.length : ℝ)
  | [] => by simp [hφ.2.map_one]
  | p :: tl => by
    have hsharp := abs_apply_commutator_list_prod_sharp_le hφ (p :: tl) (by simp)
    linarith [quasimorphismDefect_nonneg φ]

/-- If `g : G` is a product of `k ≥ 1` simple commutators, `|φ g| ≤ (2 * k - 1) * D(φ)`. -/
theorem IsHomogeneousQuasimorphism.abs_apply_le_of_isCommutatorProduct {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) {k : ℕ} {g : G}
    (hk : IsCommutatorProduct k g) (hk1 : 1 ≤ k) :
    |φ g| ≤ (2 * (k : ℝ) - 1) * quasimorphismDefect φ := by
  rcases isCommutatorProduct_iff.mp hk with ⟨l, rfl, rfl⟩
  exact abs_apply_commutator_list_prod_sharp_le hφ l hk1

/-- For every `g : ↥(_root_.commutator G)`, `|φ g| ≤ 2 * cl(g) * D(φ)`. -/
theorem IsHomogeneousQuasimorphism.abs_apply_le_two_mul_commutatorLength {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) (g : ↥(_root_.commutator G)) :
    |φ g.1| ≤ 2 * (commutatorLength g : ℝ) * quasimorphismDefect φ := by
  rcases eq_or_ne (commutatorLength g) 0 with h0 | hne0
  · simp [commutatorLength_eq_zero_iff.mp h0, hφ.2.map_one]
  · have hle := IsHomogeneousQuasimorphism.abs_apply_le_of_isCommutatorProduct hφ
      (isCommutatorProduct_commutatorLength g) (Nat.pos_of_ne_zero hne0)
    nlinarith [quasimorphismDefect_nonneg φ]

/-- **Bavard's lower bound**: $|\varphi(g)| \le 2 D(\varphi)\,\mathrm{scl}(g)$ on $[G, G]$. -/
theorem abs_apply_le_two_mul_defect_mul_scl {φ : G → ℝ} (hφ : IsHomogeneousQuasimorphism φ)
    (g : commutator G) : |φ g.1| ≤ 2 * quasimorphismDefect φ * stableCommutatorLength g := by
  by_cases hD : quasimorphismDefect φ = 0
  · obtain ⟨l, _, hprod⟩ := exists_list_of_commutatorLength g
    have hle := abs_apply_commutator_list_prod_le hφ l; rw [hprod, hD] at hle; simpa [hD] using hle
  · have hD_pos : 0 < 2 * quasimorphismDefect φ := by
      linarith [lt_of_le_of_ne (quasimorphismDefect_nonneg φ) (Ne.symm hD)]
    rw [← div_le_iff₀' hD_pos]; refine le_stableCommutatorLength_iff.2 fun m hm ↦ ?_
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_le_div_iff₀ hD_pos hm_pos]
    obtain ⟨l, hlen, hprod⟩ := exists_list_of_commutatorLength (g ^ m)
    have hpow : |φ g.1| * (m : ℝ) = |φ (g ^ m).1| := by
      change |φ g.1| * (m : ℝ) = |φ (g.1 ^ m)|
      rw [hφ.2.map_pow, abs_mul, abs_of_pos hm_pos, mul_comm]
    have hle := abs_apply_commutator_list_prod_le hφ l; rw [hprod, hlen] at hle; linarith

/-- Any homogeneous quasimorphism of defect `0` vanishes identically on `_root_.commutator G`. -/
theorem IsHomogeneousQuasimorphism.apply_mem_commutator_eq_zero_of_quasimorphismDefect_eq_zero
    {φ : G → ℝ} (hφ : IsHomogeneousQuasimorphism φ) (h0 : quasimorphismDefect φ = 0)
    {g : G} (hg : g ∈ _root_.commutator G) : φ g = 0 := by
  have hle := abs_apply_le_two_mul_defect_mul_scl hφ ⟨g, hg⟩
  rw [h0, mul_zero, zero_mul] at hle
  exact abs_nonpos_iff.mp hle

end Defs

section DegreeTwo
variable {G : Type} [Group G]

/-- $2$-cochain $(\delta^1 \varphi)(g_0, g_1) = \varphi(g_1) - \varphi(g_0 g_1) + \varphi(g_0)$. -/
def coboundaryTwoCochain (φ : G → ℝ) (g : Fin 2 → G) : ℝ := φ (g 1) - φ (g 0 * g 1) + φ (g 0)

/-- Evaluation formula for `PaperLib.Group.coboundaryTwoCochain`. -/
@[simp] lemma coboundaryTwoCochain_apply (φ : G → ℝ) (g : Fin 2 → G) :
    coboundaryTwoCochain φ g = φ (g 1) - φ (g 0 * g 1) + φ (g 0) := by rfl

/-- `coboundaryTwoCochain φ` equals the inhomogeneous $1$-coboundary $\delta^1(x \mapsto
\varphi(x_0))$ for trivial real coefficients. -/
lemma coboundaryTwoCochain_eq_d (φ : G → ℝ) : coboundaryTwoCochain φ =
    inhomogeneousCochains.d (Rep.of (Representation.trivial ℝ G ℝ)) 1 (fun x ↦ φ (x 0)) := by
  ext g; rw [groupCohomology.inhomogeneousCochains_d_one_apply]; simp [coboundaryTwoCochain_apply]

/-- The $2$-coboundary of a quasimorphism is a bounded inhomogeneous $2$-cochain. -/
lemma isBoundedInhomogeneousCochain_coboundaryTwoCochain {φ : G → ℝ} (hφ : IsQuasimorphism φ) :
    PaperLib.groupCohomology.IsBoundedInhomogeneousCochain G ℝ 2 (coboundaryTwoCochain φ) :=
  (PaperLib.groupCohomology.isBoundedInhomogeneousCochain_iff _).2 ⟨quasimorphismDefect φ,
    quasimorphismDefect_nonneg φ, fun g ↦ by
      rw [Real.norm_eq_abs, coboundaryTwoCochain_apply, ← abs_neg]
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
        hφ.abs_map_mul_sub_le (g 0) (g 1)⟩

/-- The supremum seminorm of `coboundaryTwoCochain φ` equals the quasimorphism defect
$D(\varphi)$. -/
lemma supSeminorm_coboundaryTwoCochain {φ : G → ℝ} (hφ : IsQuasimorphism φ) :
    PaperLib.groupCohomology.inhomogeneousCochainSupSeminorm (coboundaryTwoCochain φ) =
      quasimorphismDefect φ := by
  refine le_antisymm (PaperLib.groupCohomology.inhomogeneousCochainSupSeminorm_le fun g ↦ ?_)
    (quasimorphismDefect_le fun g h ↦ ?_)
  · rw [Real.norm_eq_abs, coboundaryTwoCochain_apply, ← abs_neg]
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      hφ.abs_map_mul_sub_le (g 0) (g 1)
  · have hle := PaperLib.groupCohomology.norm_apply_le_inhomogeneousCochainSupSeminorm
      (isBoundedInhomogeneousCochain_coboundaryTwoCochain hφ) ![g, h]
    rwa [Real.norm_eq_abs, show coboundaryTwoCochain φ ![g, h] = -(φ (g * h) - φ g - φ h) by
      simp [coboundaryTwoCochain_apply]; ring, abs_neg] at hle

/-- For any $\varphi \colon G \to \mathbb{R}$, `coboundaryTwoCochain φ` is an inhomogeneous
$2$-cocycle. -/
lemma d_coboundaryTwoCochain (φ : G → ℝ) :
    inhomogeneousCochains.d (Rep.of (Representation.trivial ℝ G ℝ)) 2
      (coboundaryTwoCochain φ) = 0 := by
  rw [coboundaryTwoCochain_eq_d]
  simpa using ConcreteCategory.congr_hom
    (groupCohomology.inhomogeneousCochains.d_comp_d 1 (Rep.of (Representation.trivial ℝ G ℝ)))
    (fun x : Fin 1 → G ↦ φ (x 0))

private lemma isQuasimorphism_of_coboundaryTwoCochain_bounded {ψ : G → ℝ}
    (hb : PaperLib.groupCohomology.IsBoundedInhomogeneousCochain G ℝ 2 (coboundaryTwoCochain ψ)) :
    IsQuasimorphism ψ :=
  isQuasimorphism_iff.mpr
    ⟨PaperLib.groupCohomology.inhomogeneousCochainSupSeminorm (coboundaryTwoCochain ψ),
      PaperLib.groupCohomology.inhomogeneousCochainSupSeminorm_nonneg _, fun g h ↦ by
        have hle :=
          PaperLib.groupCohomology.norm_apply_le_inhomogeneousCochainSupSeminorm hb ![g, h]
        rwa [Real.norm_eq_abs, show coboundaryTwoCochain ψ ![g, h] = -(ψ (g * h) - ψ g - ψ h) by
          simp [coboundaryTwoCochain_apply]; ring, abs_neg] at hle⟩

private lemma coboundaryTwoCochain_sub_of_d_eq {φ : G → ℝ}
    {z : (Fin 2 → G) → ℝ} {b : (Fin 1 → G) → ℝ}
    (h : inhomogeneousCochains.d (Rep.of (Representation.trivial ℝ G ℝ)) 1 b =
      coboundaryTwoCochain φ - z) : z = coboundaryTwoCochain (fun x ↦ φ x - b (fun _ ↦ x)) := by
  ext g; have hg := congrFun h g; rw [groupCohomology.inhomogeneousCochains_d_one_apply] at hg
  simp only [Representation.trivial_apply, Pi.sub_apply, coboundaryTwoCochain_apply] at hg ⊢
  linarith

/-- Coboundary map $\beta_G \colon \mathrm{QM}_h(G) \to H_b^2(G; \mathbb{R})$. -/
def quasimorphismToBoundedH2 (hρ := PaperLib.Representation.isUniformlyBounded_trivial) :
    homogeneousQuasimorphismSubmodule G →ₗ[ℝ]
      PaperLib.groupCohomology.boundedGroupCohomology (Representation.trivial ℝ G ℝ) hρ 2 :=
  LinearMap.comp
    (PaperLib.groupCohomology.boundedGroupCohomologyπ (Representation.trivial ℝ G ℝ) hρ 2)
    ({ toFun := fun φ ↦ PaperLib.groupCohomology.boundedCocyclesMk (coboundaryTwoCochain φ.1)
         (isBoundedInhomogeneousCochain_coboundaryTwoCochain φ.2.1)
         (d_coboundaryTwoCochain φ.1)
       map_add' := fun φ ψ ↦ Subtype.ext <| funext fun g ↦ by
         simp only [PaperLib.groupCohomology.boundedCocyclesMk_coe, Submodule.coe_add,
           Pi.add_apply, coboundaryTwoCochain_apply]; ring
       map_smul' := fun r φ ↦ Subtype.ext <| funext fun g ↦ by
         simp only [PaperLib.groupCohomology.boundedCocyclesMk_coe, SetLike.val_smul,
           Pi.smul_apply, smul_eq_mul, RingHom.id_apply, coboundaryTwoCochain_apply]; ring } :
      homogeneousQuasimorphismSubmodule G →ₗ[ℝ]
        PaperLib.groupCohomology.boundedCocyclesSubmodule (Representation.trivial ℝ G ℝ) 2)

/-- Evaluation formula for `quasimorphismToBoundedH2` as the cohomology class of
`coboundaryTwoCochain φ.1`. -/
lemma quasimorphismToBoundedH2_apply
    (hρ := PaperLib.Representation.isUniformlyBounded_trivial)
    (φ : homogeneousQuasimorphismSubmodule G) : quasimorphismToBoundedH2 hρ φ =
      PaperLib.groupCohomology.boundedGroupCohomologyπ _ hρ 2
        (PaperLib.groupCohomology.boundedCocyclesMk
          (coboundaryTwoCochain φ.1) (isBoundedInhomogeneousCochain_coboundaryTwoCochain φ.2.1)
          (d_coboundaryTwoCochain φ.1)) := by
  rfl

/-- Exactness at $\mathrm{QM}_h(G)$: $\ker(\beta_G) = \mathrm{Hom}(G, \mathbb{R})$. -/
theorem quasimorphismToBoundedH2_eq_zero_iff
    (hρ := PaperLib.Representation.isUniformlyBounded_trivial)
    (φ : homogeneousQuasimorphismSubmodule G) :
    quasimorphismToBoundedH2 hρ φ = 0 ↔ ∀ g h : G, φ.1 (g * h) = φ.1 g + φ.1 h := by
  rw [quasimorphismToBoundedH2_apply,
    PaperLib.groupCohomology.boundedGroupCohomologyπ_eq_zero_iff_succ]
  refine ⟨?_, fun hhom ↦ ⟨0, PaperLib.groupCohomology.isBoundedInhomogeneousCochain_zero G ℝ 1, by
    rw [map_zero, PaperLib.groupCohomology.boundedCocyclesMk_coe]; ext g
    rw [Pi.zero_apply, coboundaryTwoCochain_apply, hhom (g 0) (g 1)]; ring⟩⟩
  rintro ⟨b, hb_bdd, hb_eq⟩
  have h0 := coboundaryTwoCochain_sub_of_d_eq (φ := φ.1) (z := 0) (b := b)
    (by rw [hb_eq, PaperLib.groupCohomology.boundedCocyclesMk_coe, sub_zero])
  have hψ_hom : ∀ g h : G,
      (φ.1 (g * h) - b (fun _ ↦ g * h)) = (φ.1 g - b (fun _ ↦ g)) + (φ.1 h - b (fun _ ↦ h)) :=
    fun g h ↦ by
      have hgh := congrFun h0.symm ![g, h]
      simp only [Pi.zero_apply, coboundaryTwoCochain_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hgh; linarith
  obtain ⟨C, _, hC⟩ := (PaperLib.groupCohomology.isBoundedInhomogeneousCochain_iff _).1 hb_bdd
  have hψ_homog : IsHomogeneousQuasimorphism (fun g ↦ φ.1 g - b (fun _ ↦ g)) := by
    simpa [addMonoidHomOfMapMul_apply] using
      (isHomogeneousQuasimorphism_of_addMonoidHom
        (addMonoidHomOfMapMul (fun g ↦ φ.1 g - b (fun _ ↦ g)) hψ_hom)).1
  have hφ_eq : φ.1 = homogenizeQuasimorphism (fun g ↦ φ.1 g - b (fun _ ↦ g)) :=
    (hψ_homog.1.exists_abs_sub_le_iff_eq_homogenizeQuasimorphism φ.2).mp
      ⟨C, fun g ↦ by have hg := hC (fun _ ↦ g); rw [Real.norm_eq_abs] at hg; simpa using hg⟩
  rw [hφ_eq, hψ_homog.homogenizeQuasimorphism_eq]; exact hψ_hom

/-- Exactness at $H_b^2$: $\mathrm{im}(\beta_G) = \ker(c_G^2 \colon H_b^2 \to H^2)$. -/
theorem range_quasimorphismToBoundedH2
    (hρ := PaperLib.Representation.isUniformlyBounded_trivial) :
    LinearMap.range (quasimorphismToBoundedH2 (G := G) hρ) =
      LinearMap.ker (PaperLib.groupCohomology.boundedGroupCohomologyComparison _ hρ 2).hom := by
  ext α; rw [LinearMap.mem_range, LinearMap.mem_ker]; constructor
  · rintro ⟨φ, rfl⟩; rw [quasimorphismToBoundedH2_apply]
    exact (PaperLib.groupCohomology.boundedGroupCohomologyComparison_π_eq_zero_iff_succ _ hρ 1 _).2
      ⟨fun x ↦ φ.1 (x 0), by
        rw [PaperLib.groupCohomology.boundedCocyclesMk_coe, coboundaryTwoCochain_eq_d]⟩
  · intro hker
    obtain ⟨z, rfl⟩ := PaperLib.groupCohomology.boundedGroupCohomologyπ_surjective _ hρ 2 α
    obtain ⟨f, hf⟩ :=
      (PaperLib.groupCohomology.boundedGroupCohomologyComparison_π_eq_zero_iff_succ _ hρ 1 z).1 hker
    let φ₀ : G → ℝ := fun g ↦ f (fun _ ↦ g)
    have hz_eq : z.1 = coboundaryTwoCochain φ₀ := funext fun g ↦ by
      have hg := congrFun hf g; rw [groupCohomology.inhomogeneousCochains_d_one_apply] at hg
      simp only [Representation.trivial_apply, coboundaryTwoCochain_apply, φ₀] at hg ⊢; linarith
    have hφ₀_qm := isQuasimorphism_of_coboundaryTwoCochain_bounded
      (hz_eq ▸ PaperLib.groupCohomology.boundedCocyclesSubmodule_isBounded z)
    refine ⟨⟨homogenizeQuasimorphism φ₀,
      hφ₀_qm.isHomogeneousQuasimorphism_homogenizeQuasimorphism⟩, ?_⟩
    rw [quasimorphismToBoundedH2_apply, eq_comm,
      PaperLib.groupCohomology.boundedGroupCohomologyπ_eq_iff_succ]
    refine ⟨fun x ↦ φ₀ (x 0) - homogenizeQuasimorphism φ₀ (x 0),
      (PaperLib.groupCohomology.isBoundedInhomogeneousCochain_iff _).2
        ⟨quasimorphismDefect φ₀, quasimorphismDefect_nonneg φ₀, fun x ↦ by
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact hφ₀_qm.abs_homogenizeQuasimorphism_sub_le (x 0)⟩,
      funext fun g ↦ ?_⟩
    rw [groupCohomology.inhomogeneousCochains_d_one_apply, hz_eq]
    simp only [Representation.trivial_apply, PaperLib.groupCohomology.boundedCocyclesMk_coe,
      Pi.sub_apply, coboundaryTwoCochain_apply]; ring

/-- **Bavard's Gromov-norm upper bound**: $\|\beta_G(\varphi)\|_\infty \le D(\varphi)$. -/
theorem seminorm_quasimorphismToBoundedH2_le
    (hρ := PaperLib.Representation.isUniformlyBounded_trivial)
    (φ : homogeneousQuasimorphismSubmodule G) :
    PaperLib.groupCohomology.boundedGroupCohomologySeminorm (quasimorphismToBoundedH2 hρ φ) ≤
      quasimorphismDefect φ.1 := by
  rw [quasimorphismToBoundedH2_apply]
  exact (PaperLib.groupCohomology.boundedGroupCohomologySeminorm_π_le _).trans_eq <| by
    rw [PaperLib.groupCohomology.boundedCocyclesMk_coe, supSeminorm_coboundaryTwoCochain φ.2.1]

/-- **Bavard's lower bound**: $\frac{1}{2} D(\varphi) \le \|\beta_G(\varphi)\|_\infty$. -/
theorem quasimorphismDefect_le_two_mul_seminorm
    (hρ := PaperLib.Representation.isUniformlyBounded_trivial)
    (φ : homogeneousQuasimorphismSubmodule G) :
    (1 / 2 : ℝ) * quasimorphismDefect φ.1 ≤
      PaperLib.groupCohomology.boundedGroupCohomologySeminorm (quasimorphismToBoundedH2 hρ φ) := by
  refine PaperLib.groupCohomology.le_boundedGroupCohomologySeminorm_iff.2 fun z hz ↦ ?_
  rw [quasimorphismToBoundedH2_apply, eq_comm,
    PaperLib.groupCohomology.boundedGroupCohomologyπ_eq_iff_succ] at hz
  obtain ⟨b, hb_bdd, hb_eq⟩ := hz; rw [PaperLib.groupCohomology.boundedCocyclesMk_coe] at hb_eq
  let ψ : G → ℝ := fun x ↦ φ.1 x - b (fun _ ↦ x)
  have hz_eq : z.1 = coboundaryTwoCochain ψ := coboundaryTwoCochain_sub_of_d_eq hb_eq
  have hψ_qm := isQuasimorphism_of_coboundaryTwoCochain_bounded
    (hz_eq ▸ PaperLib.groupCohomology.boundedCocyclesSubmodule_isBounded z)
  obtain ⟨B, _, hB⟩ := (PaperLib.groupCohomology.isBoundedInhomogeneousCochain_iff b).1 hb_bdd
  have hhom : φ.1 = homogenizeQuasimorphism ψ :=
    (hψ_qm.exists_abs_sub_le_iff_eq_homogenizeQuasimorphism φ.2).mp
      ⟨B, fun g ↦ by have hg := hB (fun _ ↦ g); rw [Real.norm_eq_abs] at hg; simpa [ψ] using hg⟩
  have hD : quasimorphismDefect φ.1 ≤ 2 * quasimorphismDefect ψ :=
    hhom ▸ quasimorphismDefect_homogenizeQuasimorphism_le ψ
  linarith [show quasimorphismDefect ψ =
      PaperLib.groupCohomology.inhomogeneousCochainSupSeminorm z.1 by
    rw [hz_eq, supSeminorm_coboundaryTwoCochain hψ_qm]]

/-- $\|\beta_G(\varphi)\|_\infty > 0 \iff \varphi \notin \mathrm{Hom}(G, \mathbb{R})$. -/
theorem seminorm_quasimorphismToBoundedH2_pos_iff
    (hρ := PaperLib.Representation.isUniformlyBounded_trivial)
    (φ : homogeneousQuasimorphismSubmodule G) :
    0 < PaperLib.groupCohomology.boundedGroupCohomologySeminorm (quasimorphismToBoundedH2 hρ φ) ↔
      ¬ ∀ g h : G, φ.1 (g * h) = φ.1 g + φ.1 h := by
  rw [← φ.2.1.quasimorphismDefect_eq_zero_iff]
  exact ⟨fun hpos _ ↦ by linarith [seminorm_quasimorphismToBoundedH2_le hρ φ], fun hDne ↦ by
    linarith [lt_of_le_of_ne (quasimorphismDefect_nonneg φ.1) (Ne.symm hDne),
      quasimorphismDefect_le_two_mul_seminorm hρ φ]⟩

/-- When $H_b^2(G; \mathbb{R}) = 0$, every $\varphi \in \mathrm{QM}_h(G)$ is additive. -/
theorem IsHomogeneousQuasimorphism.map_mul_of_isZero_boundedH2 {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ)
    {hρ : PaperLib.Representation.IsUniformlyBounded (Representation.trivial ℝ G ℝ)}
    (hzero : Limits.IsZero (PaperLib.groupCohomology.boundedGroupCohomology _ hρ 2)) (g h : G) :
    φ (g * h) = φ g + φ h :=
  let φ_elem : homogeneousQuasimorphismSubmodule G :=
    ⟨φ, (mem_homogeneousQuasimorphismSubmodule_iff φ).mpr hφ⟩
  (quasimorphismToBoundedH2_eq_zero_iff hρ φ_elem).1 (ConcreteCategory.congr_hom
    ((Limits.IsZero.iff_id_eq_zero _).1 hzero) (quasimorphismToBoundedH2 hρ φ_elem)) g h

/-- When $H_b^2(G; \mathbb{R}) = 0$, every $\varphi \in \mathrm{QM}_h(G)$ vanishes on $[G, G]$. -/
theorem IsHomogeneousQuasimorphism.apply_commutator_eq_zero_of_isZero_boundedH2 {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ)
    {hρ : PaperLib.Representation.IsUniformlyBounded (Representation.trivial ℝ G ℝ)}
    (hzero : Limits.IsZero (PaperLib.groupCohomology.boundedGroupCohomology _ hρ 2)) {g : G}
    (hg : g ∈ commutator G) : φ g = 0 := by
  let f : G →* Multiplicative ℝ :=
    { toFun x := Multiplicative.ofAdd (φ x)
      map_one' := by simp [hφ.2.map_one]
      map_mul' x y := by rw [IsHomogeneousQuasimorphism.map_mul_of_isZero_boundedH2 hφ hzero,
        ofAdd_add] }
  exact ofAdd_eq_one.mp
    (MonoidHom.mem_ker.mp (_root_.Group.Abelianization.commutator_le_ker f hg))

end DegreeTwo

section Witnesses
/-- Non-homogeneous quasimorphism $\psi(n) = \lfloor n / 2 \rfloor$ on `Multiplicative ℤ`. -/
def intFloorQuasimorphism (g : Multiplicative ℤ) : ℝ := ((Multiplicative.toAdd g / 2 : ℤ) : ℝ)

/-- Evaluation of `PaperLib.Group.intFloorQuasimorphism` on `Multiplicative ℤ`. -/
@[simp] lemma intFloorQuasimorphism_apply (g : Multiplicative ℤ) :
    intFloorQuasimorphism g = ((Multiplicative.toAdd g / 2 : ℤ) : ℝ) := by rfl

/-- `intFloorQuasimorphism` has defect $1$ on `Multiplicative ℤ` and is not homogeneous. -/
theorem isQuasimorphism_intFloorQuasimorphism : IsQuasimorphism intFloorQuasimorphism ∧
    quasimorphismDefect intFloorQuasimorphism = 1 ∧
    ¬ IsHomogeneousQuasimorphism intFloorQuasimorphism := by
  have hbound : ∀ x y : ℤ,
      |(((x + y) / 2 : ℤ) : ℝ) - (x / 2 : ℤ) - (y / 2 : ℤ)| ≤ 1 := fun x y ↦ by
    rcases (by omega : (x + y) / 2 - x / 2 - y / 2 = 0 ∨ (x + y) / 2 - x / 2 - y / 2 = 1) with
      h0 | h1
    · simp [show (((x + y) / 2 : ℤ) : ℝ) - (x / 2 : ℤ) - (y / 2 : ℤ) = (0 : ℤ) by exact_mod_cast h0]
    · simp [show (((x + y) / 2 : ℤ) : ℝ) - (x / 2 : ℤ) - (y / 2 : ℤ) = (1 : ℤ) by exact_mod_cast h1]
  have hb : ∀ g k, |intFloorQuasimorphism (g * k) - intFloorQuasimorphism g -
      intFloorQuasimorphism k| ≤ 1 := fun g k ↦ by
    simpa [intFloorQuasimorphism_apply, toAdd_mul] using hbound g.toAdd k.toAdd
  have hqm : IsQuasimorphism intFloorQuasimorphism := isQuasimorphism_iff.mpr ⟨1, zero_le_one, hb⟩
  refine ⟨hqm, le_antisymm (quasimorphismDefect_le hb) ?_, ?_⟩
  · have h1 := hqm.abs_map_mul_sub_le (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    norm_num [intFloorQuasimorphism_apply, ← ofAdd_add] at h1; exact h1
  · intro hhom; have h2 := hhom.2 (Multiplicative.ofAdd 1) 2
    norm_num [intFloorQuasimorphism_apply, show Multiplicative.ofAdd (1 : ℤ) ^ (2 : ℤ) =
      Multiplicative.ofAdd 2 from rfl] at h2

end Witnesses

end PaperLib.Group

/-! ### Quarter-turn winding quasimorphism on `FreeGroup (Fin 2)` -/

namespace PaperLib.FreeGroup

open _root_.FreeGroup Filter
open scoped commutatorElement Topology

/-- Compass residue in `ZMod 4` of a signed generator of `FreeGroup (Fin 2)`. -/
@[expose] def compassRes : Fin 2 × Bool → ZMod 4
  | (0, true) => 0 | (1, true) => 1 | (0, false) => 2 | (1, false) => 3

/-- Unique quarter-turn step in `{-1, 0, 1}` lifting `compassRes t - compassRes s` on non-canceling
letter transitions. -/
@[expose] def quarterStep (s t : Fin 2 × Bool) : ℤ :=
  let d := (compassRes t - compassRes s).val
  if d = 1 then 1 else if d = 3 then -1 else 0

private lemma quarterStep_inv (s t : Fin 2 × Bool) :
    quarterStep (t.1, !t.2) (s.1, !s.2) = -quarterStep s t := by
  rcases s with ⟨i, b₁⟩; rcases t with ⟨j, b₂⟩
  fin_cases i <;> fin_cases j <;> cases b₁ <;> cases b₂ <;> decide

private lemma quarterStep_mod_four (s t : Fin 2 × Bool) (h : ¬(s.1 = t.1 ∧ t.2 = !s.2)) :
    (quarterStep s t : ZMod 4) = compassRes t - compassRes s := by
  revert h; rcases s with ⟨i, b₁⟩; rcases t with ⟨j, b₂⟩
  fin_cases i <;> fin_cases j <;> cases b₁ <;> cases b₂ <;> decide

private lemma abs_quarterStep_le_one (s t : Fin 2 × Bool) : |quarterStep s t| ≤ 1 := by
  rcases s with ⟨i, b₁⟩; rcases t with ⟨j, b₂⟩
  fin_cases i <;> fin_cases j <;> cases b₁ <;> cases b₂ <;> decide

private lemma abs_quarterStep_triple_le_two (u s v : Fin 2 × Bool)
    (hus : u.1 = s.1 → u.2 = s.2) (hsv : s.1 = v.1 → (!s.2) = v.2)
    (huv : ¬(u.1 = v.1 ∧ v.2 = !u.2)) :
    |quarterStep u v - quarterStep u s - quarterStep (s.1, !s.2) v| ≤ 2 := by
  revert hus hsv huv
  rcases u with ⟨i₁, b₁⟩; rcases s with ⟨i₂, b₂⟩; rcases v with ⟨i₃, b₃⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
    cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

/-- Total quarter-turn sum along a word over `Fin 2 × Bool`. -/
@[expose] def wordTurns : List (Fin 2 × Bool) → ℤ
  | [] | [_] => 0
  | s :: t :: rest => quarterStep s t + wordTurns (t :: rest)

private lemma wordTurns_append_cons (L₁ : List (Fin 2 × Bool)) (s : Fin 2 × Bool)
    (L₂ : List (Fin 2 × Bool)) :
    wordTurns (L₁ ++ s :: L₂) = wordTurns (L₁ ++ [s]) + wordTurns (s :: L₂) := by
  induction L₁ with
  | nil => simp [wordTurns]
  | cons a tl ih =>
    cases tl with
    | nil => simp [wordTurns]
    | cons b tl' => simp only [List.cons_append, wordTurns] at ih ⊢; omega

private lemma wordTurns_snoc_snoc (U : List (Fin 2 × Bool)) (u s : Fin 2 × Bool) :
    wordTurns (U ++ [u] ++ [s]) = wordTurns (U ++ [u]) + quarterStep u s := by
  rw [List.append_assoc, List.singleton_append, wordTurns_append_cons]; simp [wordTurns]

private lemma wordTurns_invRev (L : List (Fin 2 × Bool)) :
    wordTurns (invRev L) = -wordTurns L := by
  induction L with
  | nil => rfl
  | cons s tl ih =>
    cases tl with
    | nil => simp [invRev, wordTurns]
    | cons t rest =>
      have h1 : invRev (s :: t :: rest) = invRev (t :: rest) ++ [(s.1, !s.2)] := by simp [invRev]
      have h2 : invRev (t :: rest) = invRev rest ++ [(t.1, !t.2)] := by simp [invRev]
      rw [h1, h2, wordTurns_snoc_snoc, ← h2, ih]; simp only [wordTurns, quarterStep_inv]; omega

private lemma abs_wordTurns_append_sub (L₁ L₂ : List (Fin 2 × Bool)) :
    |wordTurns (L₁ ++ L₂) - wordTurns L₁ - wordTurns L₂| ≤ 1 := by
  rcases L₁.eq_nil_or_concat with rfl | ⟨U, s, rfl⟩
  · simp [wordTurns]
  · rw [List.concat_eq_append]
    rcases L₂ with _ | ⟨t, V⟩
    · simp [wordTurns]
    · have hwt : wordTurns ((U ++ [s]) ++ (t :: V)) =
          wordTurns (U ++ [s]) + quarterStep s t + wordTurns (t :: V) := by
        rw [wordTurns_append_cons, wordTurns_snoc_snoc]
      rw [show wordTurns ((U ++ [s]) ++ (t :: V)) - wordTurns (U ++ [s]) - wordTurns (t :: V) =
        quarterStep s t by rw [hwt]; ring]
      exact abs_quarterStep_le_one s t

private lemma not_inv_of_imp {a b : Fin 2 × Bool} (h : a.1 = b.1 → a.2 = b.2) :
    ¬(a.1 = b.1 ∧ b.2 = !a.2) := fun ⟨h1, h2⟩ ↦ by
  have h3 := h h1; rcases a with ⟨_, b₁⟩; rcases b with ⟨_, b₂⟩
  cases b₁ <;> cases b₂ <;> cases h2 <;> cases h3

private lemma isReduced_append_cons_of_not_inv
    (U : List (Fin 2 × Bool)) (s t : Fin 2 × Bool) (V : List (Fin 2 × Bool))
    (h₁ : IsReduced (U ++ [s])) (h₂ : IsReduced (t :: V)) (hst : ¬(s.1 = t.1 ∧ t.2 = !s.2)) :
    IsReduced ((U ++ [s]) ++ (t :: V)) := by
  have hmid : IsReduced ([s] ++ [t]) := by
    simp only [List.singleton_append, isReduced_cons_cons, IsReduced.singleton, and_true]
    rcases s with ⟨i, b₁⟩; rcases t with ⟨j, b₂⟩; cases b₁ <;> cases b₂ <;> simp_all
  have hleft : IsReduced (U ++ ([s] ++ [t])) := by
    rw [← List.append_assoc]; exact IsReduced.append_overlap h₁ hmid (by simp)
  have hright : IsReduced (([s] ++ [t]) ++ V) := by
    rw [List.append_assoc]; exact IsReduced.append_overlap hmid h₂ (by simp)
  simpa [List.append_assoc] using IsReduced.append_overlap hleft hright (by simp)

private lemma wordTurns_reduce_append_defect
    (L₁ L₂ : List (Fin 2 × Bool)) (h₁ : IsReduced L₁) (h₂ : IsReduced L₂) :
    |wordTurns (reduce (L₁ ++ L₂)) - wordTurns L₁ - wordTurns L₂| ≤ 2 := by
  induction hn : L₁.length + L₂.length using Nat.strong_induction_on generalizing L₁ L₂ with
  | ind n ih =>
    rcases L₁.eq_nil_or_concat with rfl | ⟨U, s, rfl⟩
    · simp [h₂.reduce_eq, wordTurns]
    · rw [List.concat_eq_append] at h₁ hn ⊢
      rcases L₂ with _ | ⟨t, V⟩
      · simp [h₁.reduce_eq, wordTurns]
      · by_cases hst : s.1 = t.1 ∧ t.2 = !s.2
        · obtain rfl : t = (s.1, !s.2) := Prod.ext hst.1.symm hst.2
          have hred_eq : reduce ((U ++ [s]) ++ (s.1, !s.2) :: V) = reduce (U ++ V) := by
            apply reduce.sound; rw [List.append_assoc]; exact Quot.sound Red.Step.not
          rw [hred_eq]
          have hU : IsReduced U := h₁.infix ⟨[], [s], by simp⟩
          have hV : IsReduced V := h₂.infix ⟨[(s.1, !s.2)], [], by simp⟩
          rcases U.eq_nil_or_concat with rfl | ⟨U', u, rfl⟩
          · simp only [List.nil_append, hV.reduce_eq, wordTurns]
            rcases V with _ | ⟨v, V'⟩
            · simp [wordTurns]
            · have hbnd := abs_quarterStep_le_one (s.1, !s.2) v
              rw [show wordTurns ((s.1, !s.2) :: v :: V') =
                    quarterStep (s.1, !s.2) v + wordTurns (v :: V') from rfl,
                  show wordTurns (v :: V') - 0 -
                    (quarterStep (s.1, !s.2) v + wordTurns (v :: V')) =
                    -quarterStep (s.1, !s.2) v by ring, abs_neg]; omega
          · rw [List.concat_eq_append] at h₁ hU hn ⊢
            rcases V with _ | ⟨v, V'⟩
            · simp only [List.append_nil, hU.reduce_eq, wordTurns_snoc_snoc]
              have hbnd := abs_quarterStep_le_one u s
              rw [show wordTurns (U' ++ [u]) - (wordTurns (U' ++ [u]) + quarterStep u s) -
                    wordTurns [(s.1, !s.2)] = -quarterStep u s by simp [wordTurns], abs_neg]; omega
            · by_cases huv : u.1 = v.1 ∧ v.2 = !u.2
              · obtain rfl : v = (u.1, !u.2) := Prod.ext huv.1.symm huv.2
                have h_ih := ih _ (by rw [← hn]; simp; omega)
                  (U' ++ [u]) ((u.1, !u.2) :: V') hU hV rfl
                have hwt1 := wordTurns_snoc_snoc U' u s
                have hwt2 : wordTurns ((s.1, !s.2) :: (u.1, !u.2) :: V') =
                    quarterStep (s.1, !s.2) (u.1, !u.2) + wordTurns ((u.1, !u.2) :: V') := rfl
                have hcanc : quarterStep u s + quarterStep (s.1, !s.2) (u.1, !u.2) = 0 := by
                  rw [quarterStep_inv]; omega
                rwa [show wordTurns (reduce ((U' ++ [u]) ++ (u.1, !u.2) :: V')) -
                    wordTurns (U' ++ [u] ++ [s]) -
                    wordTurns ((s.1, !s.2) :: (u.1, !u.2) :: V') =
                    wordTurns (reduce ((U' ++ [u]) ++ (u.1, !u.2) :: V')) -
                    wordTurns (U' ++ [u]) - wordTurns ((u.1, !u.2) :: V') by rw [hwt1, hwt2]; omega]
              · rw [(isReduced_append_cons_of_not_inv U' u v V' hU hV huv).reduce_eq]
                have hus_red : IsReduced [u, s] := h₁.infix ⟨U', [], by simp⟩
                have hsv_red : IsReduced [(s.1, !s.2), v] := h₂.infix ⟨[], V', by simp⟩
                have hus : u.1 = s.1 → u.2 = s.2 := (isReduced_cons_cons.mp hus_red).1
                have hsv : s.1 = v.1 → (!s.2) = v.2 := (isReduced_cons_cons.mp hsv_red).1
                have hwt_uv : wordTurns ((U' ++ [u]) ++ (v :: V')) =
                    wordTurns (U' ++ [u]) + quarterStep u v + wordTurns (v :: V') := by
                  rw [wordTurns_append_cons, wordTurns_snoc_snoc]
                have hwt1 := wordTurns_snoc_snoc U' u s
                have hwt2 : wordTurns ((s.1, !s.2) :: v :: V') =
                    quarterStep (s.1, !s.2) v + wordTurns (v :: V') := rfl
                have htrip := abs_quarterStep_triple_le_two u s v hus hsv huv
                rwa [show wordTurns ((U' ++ [u]) ++ (v :: V')) -
                    wordTurns (U' ++ [u] ++ [s]) - wordTurns ((s.1, !s.2) :: v :: V') =
                    quarterStep u v - quarterStep u s - quarterStep (s.1, !s.2) v by
                  rw [hwt_uv, hwt1, hwt2]; ring]
        · rw [(isReduced_append_cons_of_not_inv U s t V h₁ h₂ hst).reduce_eq]
          have hwt : wordTurns ((U ++ [s]) ++ (t :: V)) =
              wordTurns (U ++ [s]) + quarterStep s t + wordTurns (t :: V) := by
            rw [wordTurns_append_cons, wordTurns_snoc_snoc]
          have hbnd := abs_quarterStep_le_one s t
          rw [show wordTurns ((U ++ [s]) ++ (t :: V)) - wordTurns (U ++ [s]) - wordTurns (t :: V) =
            quarterStep s t by rw [hwt]; ring]; omega

private lemma wordTurns_mod_four (a : Fin 2 × Bool) (tl : List (Fin 2 × Bool))
    (b : Fin 2 × Bool) (h : IsReduced (a :: tl ++ [b])) :
    (wordTurns (a :: tl ++ [b]) : ZMod 4) = compassRes b - compassRes a := by
  induction tl generalizing a with
  | nil =>
    simpa [wordTurns] using quarterStep_mod_four a b (not_inv_of_imp (isReduced_cons_cons.mp h).1)
  | cons c tl' ih =>
    simp only [List.cons_append] at h ⊢
    have hstep := quarterStep_mod_four a c (not_inv_of_imp (isReduced_cons_cons.mp h).1)
    simp only [wordTurns, Int.cast_add, hstep]
    rw [show c :: (tl' ++ [b]) = c :: tl' ++ [b] from rfl, ih c (isReduced_cons_cons.mp h).2]; ring

private lemma wordTurns_replicate_cyclicallyReduced
    (L : List (Fin 2 × Bool)) (hL : IsCyclicallyReduced L) (hne : L ≠ []) :
    ∃ k : ℤ, (∀ n : ℕ, wordTurns (List.replicate (n + 1) L).flatten =
        (n + 1 : ℤ) * (4 * k) - (4 * k - wordTurns L)) ∧ |wordTurns L - 4 * k| ≤ 1 := by
  rcases L with _ | ⟨a, tl⟩; · contradiction
  rcases tl.eq_nil_or_concat with rfl | ⟨mid, b, rfl⟩
  · refine ⟨0, fun n ↦ ?_, by simp [wordTurns]⟩
    induction n with
    | zero => simp [wordTurns]
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.singleton_append]
      rw [show (List.replicate (n + 1) [a]).flatten = a :: (List.replicate n [a]).flatten by
            rw [List.replicate_succ, List.flatten_cons, List.singleton_append]] at ih ⊢
      have hqa : quarterStep a a = 0 := by
        rcases a with ⟨i, bo⟩; fin_cases i <;> cases bo <;> decide
      simpa [wordTurns, hqa] using ih
  · rw [List.concat_eq_append] at hL ⊢
    have hba_imp : b.1 = a.1 → b.2 = a.2 := by
      rw [show a :: (mid ++ [b]) = a :: mid ++ [b] from rfl,
          isCyclicallyReduced_cons_append_iff] at hL
      exact hL.2
    have hmod_L : (wordTurns (a :: (mid ++ [b])) : ZMod 4) = compassRes b - compassRes a :=
      wordTurns_mod_four a mid b hL.isReduced
    have hmod_ba : (quarterStep b a : ZMod 4) = compassRes a - compassRes b :=
      quarterStep_mod_four b a (not_inv_of_imp hba_imp)
    have hsum_zero : ((wordTurns (a :: (mid ++ [b])) + quarterStep b a : ℤ) : ZMod 4) = 0 := by
      push_cast; rw [hmod_L, hmod_ba]; ring
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hsum_zero
    refine ⟨k, fun n ↦ ?_, ?_⟩
    · induction n with
      | zero => simp
      | succ n ih =>
        let W := a :: (mid ++ [b])
        have hrep : (List.replicate (n + 1) W).flatten =
            a :: (mid ++ [b] ++ (List.replicate n W).flatten) := by
          rw [List.replicate_succ, List.flatten_cons]; simp [W]
        rw [List.replicate_succ, List.flatten_cons]
        conv_lhs => rw [hrep]
        rw [show W ++ (a :: (mid ++ [b] ++ (List.replicate n W).flatten)) =
            (a :: mid ++ [b]) ++ a :: (mid ++ [b] ++ (List.replicate n W).flatten) by simp [W],
          wordTurns_append_cons,
          show wordTurns ((a :: mid ++ [b]) ++ [a]) = wordTurns W + quarterStep b a by
            simpa [W] using wordTurns_snoc_snoc (a :: mid) b a,
          ← hrep, ih, hk]
        push_cast; ring
    · rw [show wordTurns (a :: (mid ++ [b])) - 4 * k = -quarterStep b a by omega, abs_neg]
      exact abs_quarterStep_le_one b a

private lemma reduceCyclically_eq_self_of_isCyclicallyReduced
    {L : List (Fin 2 × Bool)} (h : IsCyclicallyReduced L) : reduceCyclically L = L := by
  induction L using List.bidirectionalRec with
  | nil => simp
  | singleton _ => simp
  | cons_append a mid b _ =>
    have hba : ¬(b.1 = a.1 ∧ (!b.2) = a.2) := by
      rw [show a :: (mid ++ [b]) = a :: mid ++ [b] from rfl,
          isCyclicallyReduced_cons_append_iff] at h
      rintro ⟨h1, h2⟩; have h3 := h.2 h1
      rcases a with ⟨_, b₁⟩; rcases b with ⟨_, b₂⟩; cases b₁ <;> cases b₂ <;> cases h2 <;> cases h3
    rw [reduceCyclically.cons_append, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hba),
        List.cons_append]

/-- The quarter-turn compass quasimorphism on `FreeGroup (Fin 2)`. -/
@[expose] def quarterTurnQuasimorphism (x : _root_.FreeGroup (Fin 2)) : ℝ :=
  (wordTurns (_root_.FreeGroup.toWord x) : ℝ)

/-- Definitional unfolding of `PaperLib.FreeGroup.quarterTurnQuasimorphism`. -/
theorem quarterTurnQuasimorphism_def (x : _root_.FreeGroup (Fin 2)) :
    quarterTurnQuasimorphism x = (wordTurns (_root_.FreeGroup.toWord x) : ℝ) := rfl

/-- `PaperLib.FreeGroup.quarterTurnQuasimorphism` is odd under group inversion. -/
@[simp, grind =] theorem quarterTurnQuasimorphism_inv (x : _root_.FreeGroup (Fin 2)) :
    quarterTurnQuasimorphism x⁻¹ = -quarterTurnQuasimorphism x := by
  simp [quarterTurnQuasimorphism_def, _root_.FreeGroup.toWord_inv, wordTurns_invRev]

/-- `PaperLib.FreeGroup.quarterTurnQuasimorphism` is a quasimorphism on `FreeGroup (Fin 2)`. -/
theorem isQuasimorphism_quarterTurnQuasimorphism :
    _root_.Group.IsQuasimorphism quarterTurnQuasimorphism :=
  _root_.Group.isQuasimorphism_iff.mpr ⟨2, by norm_num, fun x y ↦ by
    simp only [quarterTurnQuasimorphism_def, _root_.FreeGroup.toWord_mul]
    exact_mod_cast wordTurns_reduce_append_defect (_root_.FreeGroup.toWord x)
      (_root_.FreeGroup.toWord y) _root_.FreeGroup.isReduced_toWord
      _root_.FreeGroup.isReduced_toWord⟩

/-- The coboundary defect of `PaperLib.FreeGroup.quarterTurnQuasimorphism` is at most `2`. -/
theorem quasimorphismDefect_quarterTurnQuasimorphism_le :
    _root_.Group.quasimorphismDefect quarterTurnQuasimorphism ≤ 2 :=
  (_root_.Group.quasimorphismDefect_le_iff isQuasimorphism_quarterTurnQuasimorphism).mpr
    fun x y ↦ by
      simp only [quarterTurnQuasimorphism_def, _root_.FreeGroup.toWord_mul]
      exact_mod_cast wordTurns_reduce_append_defect (_root_.FreeGroup.toWord x)
        (_root_.FreeGroup.toWord y) _root_.FreeGroup.isReduced_toWord
        _root_.FreeGroup.isReduced_toWord

/-- The homogenized quarter-turn winding quasimorphism on `FreeGroup (Fin 2)`. -/
@[expose] def windingQuasimorphism : _root_.FreeGroup (Fin 2) → ℝ :=
  _root_.Group.homogenizeQuasimorphism quarterTurnQuasimorphism

/-- Definitional unfolding of `PaperLib.FreeGroup.windingQuasimorphism`. -/
theorem windingQuasimorphism_def :
    windingQuasimorphism = _root_.Group.homogenizeQuasimorphism quarterTurnQuasimorphism :=
  rfl

/-- `PaperLib.FreeGroup.windingQuasimorphism` is a homogeneous quasimorphism on
`FreeGroup (Fin 2)`. -/
theorem isHomogeneousQuasimorphism_windingQuasimorphism :
    _root_.Group.IsHomogeneousQuasimorphism windingQuasimorphism :=
  isQuasimorphism_quarterTurnQuasimorphism.isHomogeneousQuasimorphism_homogenizeQuasimorphism

private lemma windingQuasimorphism_cyclically_reduced_props (w : _root_.FreeGroup (Fin 2)) :
    (∃ k : ℤ, windingQuasimorphism w = 4 * (k : ℝ)) ∧
    (IsCyclicallyReduced (_root_.FreeGroup.toWord w) →
      |quarterTurnQuasimorphism w - windingQuasimorphism w| ≤ 1) := by
  rcases eq_or_ne w 1 with rfl | hw
  · exact ⟨⟨0, by simp [isHomogeneousQuasimorphism_windingQuasimorphism.2.map_one]⟩, fun _ ↦ by
      simp [quarterTurnQuasimorphism_def, _root_.FreeGroup.toWord_one, wordTurns,
        isHomogeneousQuasimorphism_windingQuasimorphism.2.map_one]⟩
  · let L := _root_.FreeGroup.toWord w
    let P := reduceCyclically.conjugator L; let C := reduceCyclically L
    have hL_red : _root_.FreeGroup.IsReduced L := _root_.FreeGroup.isReduced_toWord
    have hC_ne : C ≠ [] := fun hnil ↦ hw <| by
      have hconj : P ++ C ++ invRev P = L := reduceCyclically.conj_conjugator_reduceCyclically L
      rw [hnil, List.append_nil] at hconj
      have h1 : mk L = 1 := by rw [← hconj, ← mul_mk, ← inv_mk, mul_inv_cancel]
      rwa [mk_toWord] at h1
    obtain ⟨k, hk_pow, hk_diff⟩ :=
      wordTurns_replicate_cyclicallyReduced C (reduceCyclically.isCyclicallyReduced hL_red) hC_ne
    have ht_lim : Tendsto (fun n : ℕ ↦ quarterTurnQuasimorphism (w ^ n) / (n : ℝ)) atTop
        (𝓝 (4 * (k : ℝ))) := by
      rw [← tendsto_sub_nhds_zero_iff]
      let B : ℝ := (|(4 * k - wordTurns C : ℤ)| : ℝ) + 2
      refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
        ((tendsto_const_nhds (x := B)).div_atTop tendsto_natCast_atTop_atTop)
      change ‖quarterTurnQuasimorphism (w ^ n) / (n : ℝ) - 4 * (k : ℝ)‖ ≤ B / (n : ℝ)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
      have hnR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      let M := (List.replicate (m + 1) C).flatten
      have hpow_word : _root_.FreeGroup.toWord (w ^ (m + 1)) = P ++ M ++ invRev P :=
        (toWord_pow w (m + 1)).trans (reduceCyclically.reduce_flatten_replicate_succ hL_red m)
      have h_b1 := abs_wordTurns_append_sub (P ++ M) (invRev P)
      have h_b2 := abs_wordTurns_append_sub P M
      have h_conj_bnd : |wordTurns (P ++ M ++ invRev P) - wordTurns M| ≤ 2 := by
        rw [show wordTurns (P ++ M ++ invRev P) - wordTurns M =
          (wordTurns ((P ++ M) ++ invRev P) - wordTurns (P ++ M) - wordTurns (invRev P)) +
          (wordTurns (P ++ M) - wordTurns P - wordTurns M) by rw [wordTurns_invRev]; ring]
        exact (abs_add_le _ _).trans (by omega)
      have h_num_bnd : |(wordTurns (_root_.FreeGroup.toWord (w ^ (m + 1))) : ℝ) -
          ((m + 1 : ℕ) : ℝ) * (4 * (k : ℝ))| ≤ B := by
        rw [hpow_word]
        have hZ : |wordTurns (P ++ M ++ invRev P) - (m + 1 : ℤ) * (4 * k)| ≤
            |4 * k - wordTurns C| + 2 := by
          have htri : |wordTurns (P ++ M ++ invRev P) - (m + 1 : ℤ) * (4 * k)| ≤
              |wordTurns (P ++ M ++ invRev P) - wordTurns M| +
              |wordTurns M - (m + 1 : ℤ) * (4 * k)| := by
            rw [show wordTurns (P ++ M ++ invRev P) - (m + 1 : ℤ) * (4 * k) =
              (wordTurns (P ++ M ++ invRev P) - wordTurns M) +
              (wordTurns M - (m + 1 : ℤ) * (4 * k)) by ring]; exact abs_add_le _ _
          have h_M : wordTurns M = (m + 1 : ℤ) * (4 * k) - (4 * k - wordTurns C) := hk_pow m
          rw [show wordTurns M - (m + 1 : ℤ) * (4 * k) = -(4 * k - wordTurns C) by
            rw [h_M]; ring, abs_neg] at htri; omega
        rw [show |(wordTurns (P ++ M ++ invRev P) : ℝ) - ((m + 1 : ℕ) : ℝ) * (4 * (k : ℝ))| =
          ((|wordTurns (P ++ M ++ invRev P) - (m + 1 : ℤ) * (4 * k)| : ℤ) : ℝ) by
            rw [Int.cast_abs]; push_cast; rfl]
        dsimp only [B]; exact_mod_cast hZ
      rw [show quarterTurnQuasimorphism (w ^ (m + 1)) / ((m + 1 : ℕ) : ℝ) - 4 * (k : ℝ) =
            ((wordTurns (_root_.FreeGroup.toWord (w ^ (m + 1))) : ℝ) -
              ((m + 1 : ℕ) : ℝ) * (4 * (k : ℝ))) / ((m + 1 : ℕ) : ℝ) by
            rw [quarterTurnQuasimorphism_def]; field_simp,
          Real.norm_eq_abs, abs_div, abs_of_pos hnR]
      exact div_le_div_of_nonneg_right h_num_bnd hnR.le
    have hΦ_eq : windingQuasimorphism w = 4 * (k : ℝ) := tendsto_nhds_unique
      (isQuasimorphism_quarterTurnQuasimorphism.tendsto_homogenizeQuasimorphism w) ht_lim
    refine ⟨⟨k, hΦ_eq⟩, fun h_cyc ↦ ?_⟩
    have hC_eq_L : C = L := reduceCyclically_eq_self_of_isCyclicallyReduced h_cyc
    rw [hΦ_eq, quarterTurnQuasimorphism_def]; rw [hC_eq_L] at hk_diff
    rw [show |(wordTurns L : ℝ) - 4 * (k : ℝ)| = ((|wordTurns L - 4 * k| : ℤ) : ℝ) by
      rw [Int.cast_abs]; push_cast; rfl]
    exact_mod_cast hk_diff

/-- Every value of `PaperLib.FreeGroup.windingQuasimorphism` is an integer multiple of `4`. -/
theorem exists_int_windingQuasimorphism_eq (w : _root_.FreeGroup (Fin 2)) :
    ∃ k : ℤ, windingQuasimorphism w = 4 * (k : ℝ) :=
  (windingQuasimorphism_cyclically_reduced_props w).1

/-- On generators `FreeGroup.of i`, `PaperLib.FreeGroup.windingQuasimorphism` vanishes. -/
@[simp, grind =] theorem windingQuasimorphism_of (i : Fin 2) :
    windingQuasimorphism (of i) = 0 := by
  have hbnd := (windingQuasimorphism_cyclically_reduced_props (of i)).2 (by simp [toWord_of])
  obtain ⟨k, hk⟩ := exists_int_windingQuasimorphism_eq (of i)
  simp only [quarterTurnQuasimorphism_def, toWord_of, wordTurns, Int.cast_zero, hk, zero_sub,
    abs_neg] at hbnd
  have habs : (4 : ℝ) * |(k : ℝ)| ≤ 1 := by simpa [abs_mul] using hbnd
  have hZ : |k| < 1 := by exact_mod_cast (by linarith : |(k : ℝ)| < 1)
  simp [hk, abs_nonpos_iff.mp (show |k| ≤ 0 by omega)]

/-- On `⁅of 0, of 1⁆` in `FreeGroup (Fin 2)`, `windingQuasimorphism` evaluates to `4`. -/
theorem windingQuasimorphism_commutator_gen :
    windingQuasimorphism ⁅of (0 : Fin 2), of (1 : Fin 2)⁆ = 4 := by
  let c := ⁅of (0 : Fin 2), of (1 : Fin 2)⁆
  have hc_word : _root_.FreeGroup.toWord c = [(0, true), (1, true), (0, false), (1, false)] := by
    dsimp only [c]; rw [commutatorElement_def, of, of, inv_mk, inv_mk, mul_mk, mul_mk, mul_mk,
      toWord_mk]; decide
  have hbnd := (windingQuasimorphism_cyclically_reduced_props c).2
    (by rw [hc_word, isCyclicallyReduced_iff, _root_.FreeGroup.IsReduced]; decide)
  obtain ⟨k, hk⟩ := exists_int_windingQuasimorphism_eq c
  have hq : quarterTurnQuasimorphism c = 3 := by
    rw [quarterTurnQuasimorphism_def, hc_word]
    rw [show wordTurns [(0, true), (1, true), (0, false), (1, false)] = 3 by decide]; norm_num
  rw [hq, hk, abs_le] at hbnd
  have hZ1 : (2 : ℤ) ≤ 4 * k := by exact_mod_cast (by linarith : (2 : ℝ) ≤ 4 * (k : ℝ))
  have hZ2 : 4 * k ≤ 4 := by exact_mod_cast (by linarith : 4 * (k : ℝ) ≤ 4)
  rw [hk, show k = 1 by omega]; norm_num

/-- The coboundary defect of `PaperLib.FreeGroup.windingQuasimorphism` on `FreeGroup (Fin 2)` is
`4`. -/
theorem quasimorphismDefect_windingQuasimorphism :
    _root_.Group.quasimorphismDefect windingQuasimorphism = 4 := by
  refine le_antisymm ?_ ?_
  · rw [_root_.Group.quasimorphismDefect_le_iff isHomogeneousQuasimorphism_windingQuasimorphism.1]
    intro x y
    let L := _root_.FreeGroup.toWord (x * y)
    let P := reduceCyclically.conjugator L; let C := reduceCyclically L
    let u := mk P; let x' := u⁻¹ * x * u; let y' := u⁻¹ * y * u
    have hxy'_eq : x' * y' = mk C := by
      have hconj := congrArg mk (reduceCyclically.conj_conjugator_reduceCyclically L)
      rw [← mul_mk, ← mul_mk, ← inv_mk, mk_toWord] at hconj
      dsimp only [x', y', u]
      calc (mk P)⁻¹ * x * mk P * ((mk P)⁻¹ * y * mk P) = (mk P)⁻¹ * (x * y) * mk P := by group
        _ = (mk P)⁻¹ * (mk P * mk C * (mk P)⁻¹) * mk P := by rw [← hconj]
        _ = mk C := by group
    have hxy'_cyc : IsCyclicallyReduced (_root_.FreeGroup.toWord (x' * y')) := by
      have hC_red : IsCyclicallyReduced C :=
        reduceCyclically.isCyclicallyReduced _root_.FreeGroup.isReduced_toWord
      rw [hxy'_eq, toWord_mk, hC_red.isReduced.reduce_eq]
      exact hC_red
    have hconj_x : windingQuasimorphism x' = windingQuasimorphism x := by
      simpa [x'] using isHomogeneousQuasimorphism_windingQuasimorphism.map_conj u⁻¹ x
    have hconj_y : windingQuasimorphism y' = windingQuasimorphism y := by
      simpa [y'] using isHomogeneousQuasimorphism_windingQuasimorphism.map_conj u⁻¹ y
    have hconj_xy : windingQuasimorphism (x' * y') = windingQuasimorphism (x * y) := by
      rw [show x' * y' = u⁻¹ * (x * y) * (u⁻¹)⁻¹ by dsimp only [x', y']; group,
        isHomogeneousQuasimorphism_windingQuasimorphism.map_conj]
    have h_f_cob := (isQuasimorphism_quarterTurnQuasimorphism.abs_map_mul_sub_le x' y').trans
      quasimorphismDefect_quarterTurnQuasimorphism_le
    have h_diff_xy := (windingQuasimorphism_cyclically_reduced_props (x' * y')).2 hxy'_cyc
    have h_diff_x : |windingQuasimorphism x' - quarterTurnQuasimorphism x'| ≤ 2 := by
      exact (isQuasimorphism_quarterTurnQuasimorphism.abs_homogenizeQuasimorphism_sub_le x').trans
        quasimorphismDefect_quarterTurnQuasimorphism_le
    have h_diff_y : |windingQuasimorphism y' - quarterTurnQuasimorphism y'| ≤ 2 := by
      exact (isQuasimorphism_quarterTurnQuasimorphism.abs_homogenizeQuasimorphism_sub_le y').trans
        quasimorphismDefect_quarterTurnQuasimorphism_le
    have h_lt_8 : |windingQuasimorphism (x * y) - windingQuasimorphism x -
        windingQuasimorphism y| ≤ 7 := by
      let A := quarterTurnQuasimorphism (x' * y') - quarterTurnQuasimorphism x' -
        quarterTurnQuasimorphism y'
      let B₁ := quarterTurnQuasimorphism (x' * y') - windingQuasimorphism (x' * y')
      let B₂ := windingQuasimorphism x' - quarterTurnQuasimorphism x'
      let B₃ := windingQuasimorphism y' - quarterTurnQuasimorphism y'
      rw [← hconj_xy, ← hconj_x, ← hconj_y,
        show windingQuasimorphism (x' * y') - windingQuasimorphism x' - windingQuasimorphism y' =
          A - B₁ - B₂ - B₃ by dsimp only [A, B₁, B₂, B₃]; ring]
      linarith [abs_sub (A - B₁ - B₂) B₃, abs_sub (A - B₁) B₂, abs_sub A B₁]
    obtain ⟨k₁, hk₁⟩ := exists_int_windingQuasimorphism_eq (x * y)
    obtain ⟨k₂, hk₂⟩ := exists_int_windingQuasimorphism_eq x
    obtain ⟨k₃, hk₃⟩ := exists_int_windingQuasimorphism_eq y
    rw [hk₁, hk₂, hk₃] at h_lt_8 ⊢
    have h4 : |4 * (k₁ : ℝ) - 4 * (k₂ : ℝ) - 4 * (k₃ : ℝ)| =
        (4 : ℝ) * (|k₁ - k₂ - k₃| : ℤ) := by
      rw [Int.cast_abs]; push_cast
      rw [show 4 * (k₁ : ℝ) - 4 * (k₂ : ℝ) - 4 * (k₃ : ℝ) =
        4 * ((k₁ : ℝ) - (k₂ : ℝ) - (k₃ : ℝ)) by ring, abs_mul]; norm_num
    rw [h4] at h_lt_8 ⊢
    have hZ : 4 * |k₁ - k₂ - k₃| ≤ 7 := by exact_mod_cast h_lt_8
    have hZ_le : |k₁ - k₂ - k₃| ≤ 1 := by
      rcases le_total 0 (k₁ - k₂ - k₃) with h0 | h0
      · rw [abs_of_nonneg h0] at hZ ⊢; omega
      · rw [abs_of_nonpos h0] at hZ ⊢; omega
    have hR_le : ((|k₁ - k₂ - k₃| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hZ_le
    linarith
  · let a := of (0 : Fin 2); let b := of (1 : Fin 2)
    have hcob := isHomogeneousQuasimorphism_windingQuasimorphism.1.abs_map_mul_sub_le
      a (b * a⁻¹ * b⁻¹)
    rw [show a * (b * a⁻¹ * b⁻¹) = ⁅a, b⁆ by simp [commutatorElement_def, mul_assoc],
      windingQuasimorphism_commutator_gen, windingQuasimorphism_of,
      isHomogeneousQuasimorphism_windingQuasimorphism.map_conj,
      isHomogeneousQuasimorphism_windingQuasimorphism.2.map_inv,
      windingQuasimorphism_of] at hcob
    norm_num at hcob; exact hcob

end PaperLib.FreeGroup

end
