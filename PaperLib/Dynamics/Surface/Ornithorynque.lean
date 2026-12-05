module

public import PaperLib.Dynamics.Surface.KontsevichZorich
public import PaperLib.Dynamics.Surface.SubdivisionHomology
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# The Ornithorynque Origami $M_4$: Automorphisms, Full Veech Group, and Zero-Holonomy Action

Construction and analysis of the $12$-square genus-$4$ Ornithorynque origami $M_4$ in
$\mathcal{H}(2, 2, 2)$ (Matheus–Weitze-Schmithüsen / Matheus–Yoccoz) on `Fin 12`:
connectedness, six vertices $A_1, A_2, A_3, \mathbf{X}_1, \mathbf{Y}_1, \mathbf{Z}_1$, genus $4$,
degree-$3$ normal covering $\pi_2 : M_4 \to T_2$, $\mathrm{Aut}(M_4) \cong \mathbb{Z}/3\mathbb{Z}$,
full Veech group $\mathrm{SL}(M_4) = \mathrm{SL}_2(\mathbb{Z})$, $A_3$-rigidity, explicit
$6$-element integer basis of $H_1^{(0)}(M_4; K)$ over any characteristic-zero field $K$, exact
$48$-element $\mathrm{SL}_2(\mathbb{Z}/3\mathbb{Z}) \times \{\pm 1\}$ action parametrization,
sharp trivial-action characterization, singularity-permuting counterexample
$\widetilde{A}^3 \widetilde{B}^3$, and Kontsevich–Zorich / subdivision corollaries.

## Main declarations

- Combinatorics & covering: `ornithorynque`, `isConnected_ornithorynque`, `ornithorynqueA1`–`Z1`,
  `ornithorynqueVerticesEquiv`, `card_vertices_ornithorynque`, `genus_ornithorynque`,
  `vertexRamification_ornithorynque`, `vertexZeroOrder_ornithorynque`, `ornithorynqueProj`,
  `isCovering_ornithorynqueProj`, `isNormalCovering_ornithorynqueProj`, `ornithorynqueAutGen`,
  `card_autSubgroup_ornithorynque`, `autSubgroup_eq_one_of_fix_A3`.
- Veech group & rigidity: `ornithorynqueLiftA`, `ornithorynqueLiftB`,
  `veechSubgroup_ornithorynque`, `exists_autToAff_mul_mem_closure_ornithorynque`,
  `ornithorynque_fix_A1_A2_of_fix_A3`.
- Zero-holonomy action & corollaries: `ornithorynqueH0Chain`, `ornithorynqueH0Basis`,
  `ornithorynqueMatA`, `ornithorynqueMatB`, `ornithorynqueMatZ`,
  `ornithorynque_acts_trivially_zeroHolonomy_iff`,
  `ornithorynque_acts_trivially_zeroHolonomy_iff_fix_A123`,
  `ornithorynque_acts_trivially_of_mem_Gamma3_of_fix_all`,
  `ornithorynque_exists_trivial_action_not_fixing_singularities`,
  `exists_affInvariant_isotropic_subspace_of_ornithorynque`,
  `finrank_zeroHolonomySubmodule_ornithorynque_subdivide`.
-/

@[expose] public section

namespace Dynamics

namespace Origami

/-! ### 1. Definition and Combinatorial Invariants of the Ornithorynque Origami -/

section DefinitionAndVertices

/-- Horizontal gluing permutation $\sigma_a = (7,8,9,10,11,6)(0,1,2,3,4,5)$ on `Fin 12` of $M_4$. -/
def ornithorynqueσa : Equiv.Perm (Fin 12) :=
  ⟨![1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6], ![5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10],
    by decide, by decide⟩

lemma ornithorynqueσa_def (s : Fin 12) :
    ornithorynqueσa s = ![1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6] s := rfl

@[simp, grind =] lemma ornithorynqueσa_inv_apply (s : Fin 12) :
    ornithorynqueσa⁻¹ s = ![5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10] s := rfl

/-- Vertical gluing permutation $\sigma_b = (7,1,11,3,9,5)(8,0,10,4,6,2)$ on `Fin 12` of $M_4$. -/
def ornithorynqueσb : Equiv.Perm (Fin 12) :=
  ⟨![10, 11, 8, 9, 6, 7, 2, 1, 0, 5, 4, 3], ![8, 7, 6, 11, 10, 9, 4, 5, 2, 3, 0, 1],
    by decide, by decide⟩

lemma ornithorynqueσb_def (s : Fin 12) :
    ornithorynqueσb s = ![10, 11, 8, 9, 6, 7, 2, 1, 0, 5, 4, 3] s := rfl

@[simp, grind =] lemma ornithorynqueσb_inv_apply (s : Fin 12) :
    ornithorynqueσb⁻¹ s = ![8, 7, 6, 11, 10, 9, 4, 5, 2, 3, 0, 1] s := rfl

/-- The $12$-square genus-$4$ Ornithorynque origami $M_4$ on `Fin 12`. -/
def ornithorynque : Origami (Fin 12) := ⟨ornithorynqueσa, ornithorynqueσb⟩

lemma ornithorynque_def : ornithorynque = ⟨ornithorynqueσa, ornithorynqueσb⟩ := rfl

@[simp, grind =] lemma ornithorynque_σa : ornithorynque.σa = ornithorynqueσa := rfl

@[simp, grind =] lemma ornithorynque_σb : ornithorynque.σb = ornithorynqueσb := rfl

/-- The Ornithorynque origami $M_4$ is connected. -/
theorem isConnected_ornithorynque : ornithorynque.IsConnected := by
  rw [ornithorynque.isConnected_iff]; refine ⟨⟨0⟩, ⟨fun s₁ s₂ ↦ ?_⟩⟩
  let step : Fin 12 → Equiv.Perm (Fin 12) := fun s ↦
    if s.val < 6 then ornithorynqueσa ^ s.val
    else ornithorynqueσa ^ ((s.val + 2) % 6) * ornithorynqueσb
  have hmem : ∀ s, step s ∈ ornithorynque.monodromySubgroup := fun s ↦ by
    dsimp only [step]; split_ifs
    · exact Subgroup.pow_mem _ ornithorynque.σa_mem_monodromySubgroup _
    · exact Subgroup.mul_mem _ (Subgroup.pow_mem _ ornithorynque.σa_mem_monodromySubgroup _)
        ornithorynque.σb_mem_monodromySubgroup
  have hact : ∀ s : Fin 12, step s 0 = s := by decide
  let g₁ : ornithorynque.monodromySubgroup := ⟨step s₁, hmem s₁⟩
  let g₂ : ornithorynque.monodromySubgroup := ⟨step s₂, hmem s₂⟩
  exact ⟨g₂ * g₁⁻¹, by
    rw [mul_smul, show g₁⁻¹ • s₁ = 0 from inv_smul_eq_iff.mpr (hact s₁).symm]; exact hact s₂⟩

/-- First unramified vertex $A_1 = [4]$ ($1$-based $[5]$) of `ornithorynque`. -/
def ornithorynqueA1 : ornithorynque.Vertices := ornithorynque.vertexMk 4

/-- Second unramified vertex $A_2 = [2]$ ($1$-based $[3]$) of `ornithorynque`. -/
def ornithorynqueA2 : ornithorynque.Vertices := ornithorynque.vertexMk 2

/-- Third unramified vertex $A_3 = [0]$ ($1$-based $[1]$) of `ornithorynque`. -/
def ornithorynqueA3 : ornithorynque.Vertices := ornithorynque.vertexMk 0

/-- First order-$2$ singularity $\mathbf{X}_1 = [1]$ ($1$-based $[2,4,6]$) of `ornithorynque`. -/
def ornithorynqueX1 : ornithorynque.Vertices := ornithorynque.vertexMk 1

/-- Second order-$2$ singularity $\mathbf{Y}_1 = [7]$ ($1$-based $[8,12,10]$) of `ornithorynque`. -/
def ornithorynqueY1 : ornithorynque.Vertices := ornithorynque.vertexMk 7

/-- Third order-$2$ singularity $\mathbf{Z}_1 = [6]$ ($1$-based $[7,11,9]$) of `ornithorynque`. -/
def ornithorynqueZ1 : ornithorynque.Vertices := ornithorynque.vertexMk 6

lemma ornithorynqueA1_def : ornithorynqueA1 = ornithorynque.vertexMk 4 := rfl

lemma ornithorynqueA2_def : ornithorynqueA2 = ornithorynque.vertexMk 2 := rfl

lemma ornithorynqueA3_def : ornithorynqueA3 = ornithorynque.vertexMk 0 := rfl

lemma ornithorynqueX1_def : ornithorynqueX1 = ornithorynque.vertexMk 1 := rfl

lemma ornithorynqueY1_def : ornithorynqueY1 = ornithorynque.vertexMk 7 := rfl

lemma ornithorynqueZ1_def : ornithorynqueZ1 = ornithorynque.vertexMk 6 := rfl

private lemma vertexIdx_cornerPerm_zpow (k : ℤ) (s : Fin 12) :
    (![2, 3, 1, 3, 0, 3, 5, 4, 5, 4, 5, 4] : Fin 12 → Fin 6) ((ornithorynque.cornerPerm ^ k) s) =
      (![2, 3, 1, 3, 0, 3, 5, 4, 5, 4, 5, 4] : Fin 12 → Fin 6) s := by
  let idx : Fin 12 → Fin 6 := ![2, 3, 1, 3, 0, 3, 5, 4, 5, 4, 5, 4]
  have h1 : ∀ t, idx (ornithorynque.cornerPerm t) = idx t := by decide
  have hm1 : ∀ t, idx (ornithorynque.cornerPerm⁻¹ t) = idx t := fun t ↦ by
    rw [← h1 (ornithorynque.cornerPerm⁻¹ t), Equiv.Perm.inv_def,
      ornithorynque.cornerPerm.apply_symm_apply]
  change idx ((ornithorynque.cornerPerm ^ k) s) = idx s
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [show (n : ℤ) + 1 = 1 + n by omega, zpow_add, zpow_one]; exact (h1 _).trans ih
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = (-1) + (-n) by omega, zpow_add, zpow_neg_one]; exact (hm1 _).trans ih

/-- Explicit bijection `ornithorynque.Vertices ≃ Fin 6` ordering `(A₁, A₂, A₃, X₁, Y₁, Z₁)`. -/
def ornithorynqueVerticesEquiv : ornithorynque.Vertices ≃ Fin 6 where
  toFun v := Quotient.liftOn v (![2, 3, 1, 3, 0, 3, 5, 4, 5, 4, 5, 4] : Fin 12 → Fin 6)
    fun s₁ s₂ hrel ↦ by
      rcases (ornithorynque.vertexMk_eq_iff s₁ s₂).mp (Quotient.sound hrel) with ⟨k, rfl⟩
      exact (vertexIdx_cornerPerm_zpow k s₁).symm
  invFun i := ornithorynque.vertexMk ((![4, 2, 0, 1, 7, 6] : Fin 6 → Fin 12) i)
  left_inv v := by
    obtain ⟨s, rfl⟩ := ornithorynque.vertexMk_surjective v
    rw [ornithorynque.vertexMk_eq_iff]
    exact ⟨(![0, 0, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1] : Fin 12 → ℤ) s, by revert s; decide⟩
  right_inv i := by revert i; decide

lemma ornithorynqueVerticesEquiv_def (s : Fin 12) :
    ornithorynqueVerticesEquiv (ornithorynque.vertexMk s) =
      ![2, 3, 1, 3, 0, 3, 5, 4, 5, 4, 5, 4] s := rfl

/-- Decidable equality on `ornithorynque.Vertices` transferred from `Fin 6`. -/
instance instDecidableEqOrnithorynqueVertices : DecidableEq ornithorynque.Vertices :=
  ornithorynqueVerticesEquiv.decidableEq

@[simp, grind =] lemma ornithorynqueVerticesEquiv_A1 :
    ornithorynqueVerticesEquiv ornithorynqueA1 = 0 := rfl

@[simp, grind =] lemma ornithorynqueVerticesEquiv_A2 :
    ornithorynqueVerticesEquiv ornithorynqueA2 = 1 := rfl

@[simp, grind =] lemma ornithorynqueVerticesEquiv_A3 :
    ornithorynqueVerticesEquiv ornithorynqueA3 = 2 := rfl

@[simp, grind =] lemma ornithorynqueVerticesEquiv_X1 :
    ornithorynqueVerticesEquiv ornithorynqueX1 = 3 := rfl

@[simp, grind =] lemma ornithorynqueVerticesEquiv_Y1 :
    ornithorynqueVerticesEquiv ornithorynqueY1 = 4 := rfl

@[simp, grind =] lemma ornithorynqueVerticesEquiv_Z1 :
    ornithorynqueVerticesEquiv ornithorynqueZ1 = 5 := rfl

/-- Exhaustive classification of the six vertices of `ornithorynque`. -/
theorem eq_ornithorynque_vertex (v : ornithorynque.Vertices) :
    v = ornithorynqueA1 ∨ v = ornithorynqueA2 ∨ v = ornithorynqueA3 ∨
      v = ornithorynqueX1 ∨ v = ornithorynqueY1 ∨ v = ornithorynqueZ1 := by
  have h := ornithorynqueVerticesEquiv.symm_apply_apply v
  generalize ornithorynqueVerticesEquiv v = i at h
  fin_cases i
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.symm))))

/-- `ornithorynque` has exactly $6$ vertices. -/
@[simp, grind =] theorem card_vertices_ornithorynque : Fintype.card ornithorynque.Vertices = 6 := by
  rw [Fintype.card_congr ornithorynqueVerticesEquiv, Fintype.card_fin]

/-- `ornithorynque` has topological genus $4$. -/
@[simp, grind =] theorem genus_ornithorynque : ornithorynque.genus = 4 := by
  rw [ornithorynque.genus_of_nonempty, card_vertices_ornithorynque, Fintype.card_fin]

private lemma minimalPeriod_cornerPerm_eq_three {s : Fin 12}
    (h1 : ornithorynque.cornerPerm s ≠ s) (h2 : (ornithorynque.cornerPerm ^ 2) s ≠ s)
    (h3 : (ornithorynque.cornerPerm ^ 3) s = s) :
    Function.minimalPeriod ornithorynque.cornerPerm s = 3 := by
  have hper : Function.IsPeriodicPt ornithorynque.cornerPerm 3 s := by
    simpa only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] using h3
  have hle := Nat.le_of_dvd (by decide) (Function.IsPeriodicPt.minimalPeriod_dvd hper)
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts ⟨3, by decide, hper⟩
  have hne1 : Function.minimalPeriod ornithorynque.cornerPerm s ≠ 1 :=
    fun heq ↦ h1 (Function.minimalPeriod_eq_one_iff_isFixedPt.mp heq)
  have hne2 : Function.minimalPeriod ornithorynque.cornerPerm s ≠ 2 := fun heq ↦
    h2 (by simpa only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] using
      (heq ▸ Function.isPeriodicPt_minimalPeriod ornithorynque.cornerPerm s))
  omega

/-- Ramification indices of the six vertices of `ornithorynque`: $1$ at $A_1, A_2, A_3$ and $3$ at
$\mathbf{X}_1, \mathbf{Y}_1, \mathbf{Z}_1$ (stratum $\mathcal{H}(2, 2, 2)$). -/
@[simp, grind =] theorem vertexRamification_ornithorynque (v : ornithorynque.Vertices) :
    ornithorynque.vertexRamification v =
      if (ornithorynqueVerticesEquiv v).val < 3 then 1 else 3 := by
  rcases eq_ornithorynque_vertex v with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (by decide)
    | exact minimalPeriod_cornerPerm_eq_three (by decide) (by decide) (by decide)

/-- Zero orders of the six vertices of `ornithorynque`: $0$ at $A_1, A_2, A_3$ and $2$ at
$\mathbf{X}_1, \mathbf{Y}_1, \mathbf{Z}_1$. -/
@[simp, grind =] theorem vertexZeroOrder_ornithorynque (v : ornithorynque.Vertices) :
    ornithorynque.vertexZeroOrder v = if (ornithorynqueVerticesEquiv v).val < 3 then 0 else 2 := by
  rw [ornithorynque.vertexZeroOrder_def, vertexRamification_ornithorynque]; split_ifs <;> rfl

end DefinitionAndVertices

/-! ### 2. Degree-3 Normal Covering $M_4 \to T_2$ and Automorphism Group $\mathbb{Z}/3\mathbb{Z}$ -/

section CoveringAndAutomorphisms

/-- Degree-$3$ square projection $\pi_2 : \mathrm{Fin}\,12 \to (\mathbb{Z}/2\mathbb{Z})^2$ from
`ornithorynque` onto `torus 2`. -/
def ornithorynqueProj : Fin 12 → ZMod 2 × ZMod 2 :=
  ![(1, 1), (1, 0), (1, 1), (1, 0), (1, 1), (1, 0),
    (0, 1), (0, 0), (0, 1), (0, 0), (0, 1), (0, 0)]

lemma ornithorynqueProj_def (s : Fin 12) :
    ornithorynqueProj s =
      ![(1, 1), (1, 0), (1, 1), (1, 0), (1, 1), (1, 0),
        (0, 1), (0, 0), (0, 1), (0, 0), (0, 1), (0, 0)] s := rfl

/-- `ornithorynqueProj` is an origami covering from `ornithorynque` onto `torus 2`. -/
theorem isCovering_ornithorynqueProj :
    IsCovering ornithorynque (torus 2) ornithorynqueProj :=
  ⟨fun s ↦ by fin_cases s <;> decide, fun s ↦ by fin_cases s <;> decide⟩

@[simp, grind =] lemma vertexMap_ornithorynqueProj_A1 :
    isCovering_ornithorynqueProj.vertexMap ornithorynqueA1 = (torus 2).vertexMk (1, 1) := rfl

@[simp, grind =] lemma vertexMap_ornithorynqueProj_A2 :
    isCovering_ornithorynqueProj.vertexMap ornithorynqueA2 = (torus 2).vertexMk (1, 1) := rfl

@[simp, grind =] lemma vertexMap_ornithorynqueProj_A3 :
    isCovering_ornithorynqueProj.vertexMap ornithorynqueA3 = (torus 2).vertexMk (1, 1) := rfl

@[simp, grind =] lemma vertexMap_ornithorynqueProj_X1 :
    isCovering_ornithorynqueProj.vertexMap ornithorynqueX1 = (torus 2).vertexMk (1, 0) := rfl

@[simp, grind =] lemma vertexMap_ornithorynqueProj_Y1 :
    isCovering_ornithorynqueProj.vertexMap ornithorynqueY1 = (torus 2).vertexMk (0, 0) := rfl

@[simp, grind =] lemma vertexMap_ornithorynqueProj_Z1 :
    isCovering_ornithorynqueProj.vertexMap ornithorynqueZ1 = (torus 2).vertexMk (0, 1) := rfl

@[grind =] lemma torusVertexCornerEquiv_ornithorynqueProj_A3 :
    torusVertexCornerEquiv 2 (isCovering_ornithorynqueProj.vertexMap ornithorynqueA3) =
      ![0, 0] := by
  rw [vertexMap_ornithorynqueProj_A3, torusVertexCornerEquiv_vertexMk]
  ext k; fin_cases k <;> decide

/-- Order-$3$ deck-transformation permutation of `ornithorynque` over `torus 2`. -/
def ornithorynqueAutGenPerm : Equiv.Perm (Fin 12) :=
  ⟨![2, 3, 4, 5, 0, 1, 10, 11, 6, 7, 8, 9], ![4, 5, 0, 1, 2, 3, 8, 9, 10, 11, 6, 7],
    by decide, by decide⟩

lemma ornithorynqueAutGenPerm_def (s : Fin 12) :
    ornithorynqueAutGenPerm s = ![2, 3, 4, 5, 0, 1, 10, 11, 6, 7, 8, 9] s := rfl

/-- `ornithorynqueAutGenPerm` is a translation automorphism of `ornithorynque`. -/
theorem isTranslationAut_ornithorynqueAutGenPerm :
    ornithorynque.IsTranslationAut ornithorynqueAutGenPerm :=
  (ornithorynque.isTranslationAut_iff _).mpr ⟨by decide, by decide⟩

/-- Canonical order-$3$ generator of `ornithorynque.autSubgroup`. -/
def ornithorynqueAutGen : ornithorynque.autSubgroup :=
  ⟨ornithorynqueAutGenPerm,
    (ornithorynque.mem_autSubgroup_iff _).mpr isTranslationAut_ornithorynqueAutGenPerm⟩

lemma ornithorynqueAutGen_def :
    (ornithorynqueAutGen : Equiv.Perm (Fin 12)) = ornithorynqueAutGenPerm := rfl

@[simp, grind =] lemma ornithorynqueAutGen_pow_three : ornithorynqueAutGen ^ 3 = 1 :=
  Subtype.ext (Equiv.ext (by decide))

/-- `ornithorynqueAutGen` lies in `ornithorynque.deckSubgroup ornithorynqueProj`. -/
theorem ornithorynqueAutGen_mem_deckSubgroup :
    ornithorynqueAutGen ∈ ornithorynque.deckSubgroup ornithorynqueProj :=
  (ornithorynque.mem_deckSubgroup_iff _ _).mpr (fun s ↦ by fin_cases s <;> decide)

/-- The covering $\pi_2 : M_4 \to T_2$ is normal, with deck group generated by
`ornithorynqueAutGen`. -/
theorem isNormalCovering_ornithorynqueProj :
    IsNormalCovering ornithorynque (torus 2) ornithorynqueProj := by
  refine ⟨isCovering_ornithorynqueProj, fun s₁ s₂ hs ↦ ?_⟩
  have h2 := ornithorynqueAutGen_mem_deckSubgroup
  fin_cases s₁ <;> fin_cases s₂
  all_goals first
    | exact absurd hs (by decide) | exact ⟨1, Subgroup.one_mem _, by decide⟩
    | exact ⟨ornithorynqueAutGen, h2, by decide⟩
    | exact ⟨ornithorynqueAutGen ^ 2, Subgroup.pow_mem _ h2 2, by decide⟩

private lemma autSubgroup_eq_of_apply_zero {u v : ornithorynque.autSubgroup}
    (h0 : u.1 0 = v.1 0) : u = v := by
  apply Subtype.ext; ext s
  obtain ⟨g, hg, hgs⟩ := isConnected_ornithorynque.exists_monodromy_apply 0 s
  rw [← ornithorynque.range_freeMonodromyHom] at hg; obtain ⟨w, rfl⟩ := hg
  have hu : ornithorynque.IsCovering ornithorynque u.1 :=
    ornithorynque.isTranslationAut_def u.1 ▸ (ornithorynque.mem_autSubgroup_iff u.1).mp u.2
  have hv : ornithorynque.IsCovering ornithorynque v.1 :=
    ornithorynque.isTranslationAut_def v.1 ▸ (ornithorynque.mem_autSubgroup_iff v.1).mp v.2
  rw [← hgs, hu.map_freeMonodromyHom, hv.map_freeMonodromyHom, h0]

/-- Every translation automorphism of `ornithorynque` is $1$, `ornithorynqueAutGen`, or
`ornithorynqueAutGen ^ 2`. -/
theorem eq_one_or_autGen_or_sq (u : ornithorynque.autSubgroup) :
    u = 1 ∨ u = ornithorynqueAutGen ∨ u = ornithorynqueAutGen ^ 2 := by
  have hu : ornithorynque.IsCovering ornithorynque u.1 :=
    ornithorynque.isTranslationAut_def u.1 ▸ (ornithorynque.mem_autSubgroup_iff u.1).mp u.2
  have hc := hu.map_freeMonodromyHom cornerWord 0
  rw [ornithorynque.freeMonodromyHom_cornerWord,
    show ornithorynque.cornerPerm 0 = 0 by decide] at hc
  have hu0 : u.1 0 = 0 ∨ u.1 0 = 2 ∨ u.1 0 = 4 := by
    generalize u.1 0 = x at hc; fin_cases x <;> first | decide | exact absurd hc (by decide)
  rcases hu0 with h | h | h
  · exact Or.inl (autSubgroup_eq_of_apply_zero h)
  · exact Or.inr (Or.inl (autSubgroup_eq_of_apply_zero h))
  · exact Or.inr (Or.inr (autSubgroup_eq_of_apply_zero h))

/-- `Fintype` instance on `ornithorynque.autSubgroup`. -/
noncomputable instance instFintypeOrnithorynqueAutSubgroup :
    Fintype ornithorynque.autSubgroup := Fintype.ofFinite _

/-- The automorphism group of `ornithorynque` has cardinality $3$. -/
@[grind =] theorem card_autSubgroup_ornithorynque :
    Fintype.card ornithorynque.autSubgroup = 3 := by
  classical
  have hne : ∀ u v : ornithorynque.autSubgroup, u.1 0 ≠ v.1 0 → u ≠ v :=
    fun _ _ h heq ↦ h (congrArg (fun x ↦ x.1 0) heq)
  have h10 := hne ornithorynqueAutGen 1 (by decide)
  have h20 := hne (ornithorynqueAutGen ^ 2) 1 (by decide)
  have h21 := hne (ornithorynqueAutGen ^ 2) ornithorynqueAutGen (by decide)
  let e : Fin 3 ≃ ornithorynque.autSubgroup :=
    ⟨![1, ornithorynqueAutGen, ornithorynqueAutGen ^ 2],
      fun u ↦ if u = 1 then 0 else if u = ornithorynqueAutGen then 1 else 2,
      fun i ↦ by fin_cases i <;> simp [h10, h20, h21],
      fun u ↦ by rcases eq_one_or_autGen_or_sq u with rfl | rfl | rfl <;> simp [h10, h20, h21]⟩
  rw [← Fintype.card_congr e, Fintype.card_fin]

private lemma autGen_v {s t : Fin 12}
    (h : ornithorynqueVerticesEquiv (ornithorynque.vertexMk (ornithorynqueAutGenPerm s)) =
      ornithorynqueVerticesEquiv (ornithorynque.vertexMk t)) :
    ornithorynque.affVertexHom (ornithorynque.autToAff ornithorynqueAutGen)
      (ornithorynque.vertexMk s) = ornithorynque.vertexMk t :=
  ornithorynqueVerticesEquiv.injective
    (by rw [ornithorynque.affVertexHom_autToAff_vertexMk]; exact h)

@[simp, grind =] lemma affVertexHom_autGen_A1 :
    ornithorynque.affVertexHom (ornithorynque.autToAff ornithorynqueAutGen) ornithorynqueA1 =
      ornithorynqueA3 := autGen_v rfl

@[simp, grind =] lemma affVertexHom_autGen_A2 :
    ornithorynque.affVertexHom (ornithorynque.autToAff ornithorynqueAutGen) ornithorynqueA2 =
      ornithorynqueA1 := autGen_v rfl

@[simp, grind =] lemma affVertexHom_autGen_A3 :
    ornithorynque.affVertexHom (ornithorynque.autToAff ornithorynqueAutGen) ornithorynqueA3 =
      ornithorynqueA2 := autGen_v rfl

@[simp, grind =] lemma affVertexHom_autGen_X1 :
    ornithorynque.affVertexHom (ornithorynque.autToAff ornithorynqueAutGen) ornithorynqueX1 =
      ornithorynqueX1 := autGen_v rfl

@[simp, grind =] lemma affVertexHom_autGen_Y1 :
    ornithorynque.affVertexHom (ornithorynque.autToAff ornithorynqueAutGen) ornithorynqueY1 =
      ornithorynqueY1 := autGen_v rfl

@[simp, grind =] lemma affVertexHom_autGen_Z1 :
    ornithorynque.affVertexHom (ornithorynque.autToAff ornithorynqueAutGen) ornithorynqueZ1 =
      ornithorynqueZ1 := autGen_v rfl

/-- The stabilizer of `ornithorynqueA3` in `ornithorynque.autSubgroup` is trivial. -/
theorem autSubgroup_eq_one_of_fix_A3 {u : ornithorynque.autSubgroup}
    (hu : ornithorynque.affVertexHom (ornithorynque.autToAff u) ornithorynqueA3 =
      ornithorynqueA3) : u = 1 := by
  rcases eq_one_or_autGen_or_sq u with rfl | rfl | rfl
  · rfl
  · rw [affVertexHom_autGen_A3] at hu
    exact absurd (congrArg ornithorynqueVerticesEquiv hu) (by decide)
  · rw [map_pow, map_pow, sq, Equiv.Perm.mul_apply, affVertexHom_autGen_A3,
      affVertexHom_autGen_A2] at hu
    exact absurd (congrArg ornithorynqueVerticesEquiv hu) (by decide)

private lemma sign_affVertexHom_eq_of_perm {f : ornithorynque.Aff} {τ : Equiv.Perm (Fin 6)}
    (h0 : ornithorynqueVerticesEquiv (ornithorynque.affVertexHom f ornithorynqueA1) = τ 0)
    (h1 : ornithorynqueVerticesEquiv (ornithorynque.affVertexHom f ornithorynqueA2) = τ 1)
    (h2 : ornithorynqueVerticesEquiv (ornithorynque.affVertexHom f ornithorynqueA3) = τ 2)
    (h3 : ornithorynqueVerticesEquiv (ornithorynque.affVertexHom f ornithorynqueX1) = τ 3)
    (h4 : ornithorynqueVerticesEquiv (ornithorynque.affVertexHom f ornithorynqueY1) = τ 4)
    (h5 : ornithorynqueVerticesEquiv (ornithorynque.affVertexHom f ornithorynqueZ1) = τ 5) :
    Equiv.Perm.sign (ornithorynque.affVertexHom f) = Equiv.Perm.sign τ := by
  rw [← Equiv.Perm.sign_permCongr ornithorynqueVerticesEquiv]; congr 1
  exact Equiv.ext fun i ↦ by fin_cases i; exacts [h0, h1, h2, h3, h4, h5]

@[simp, grind =] lemma sign_affVertexHom_autGen :
    Equiv.Perm.sign (ornithorynque.affVertexHom (ornithorynque.autToAff ornithorynqueAutGen)) =
      1 := by
  rw [sign_affVertexHom_eq_of_perm (τ := Equiv.swap (0 : Fin 6) 1 * Equiv.swap (0 : Fin 6) 2)
      (by rw [affVertexHom_autGen_A1]; decide) (by rw [affVertexHom_autGen_A2]; decide)
      (by rw [affVertexHom_autGen_A3]; decide) (by rw [affVertexHom_autGen_X1]; decide)
      (by rw [affVertexHom_autGen_Y1]; decide) (by rw [affVertexHom_autGen_Z1]; decide),
    map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  decide

end CoveringAndAutomorphisms

/-! ### 3. Full Veech Group $\mathrm{SL}(M_4) = \mathrm{SL}_2(\mathbb{Z})$ and $A_3$-Rigidity -/

section VeechGroupAndRigidity

/-- Square permutation lifting `FreeGroup.cpAutA` on `ornithorynque`. -/
def ornithorynqueLiftAPerm : Equiv.Perm (Fin 12) :=
  ⟨![8, 1, 6, 3, 10, 5, 4, 7, 2, 9, 0, 11], ![10, 1, 8, 3, 6, 5, 2, 7, 0, 9, 4, 11],
    by decide, by decide⟩

lemma ornithorynqueLiftAPerm_def (s : Fin 12) :
    ornithorynqueLiftAPerm s = ![8, 1, 6, 3, 10, 5, 4, 7, 2, 9, 0, 11] s := rfl

/-- Square permutation lifting `FreeGroup.cpAutB` on `ornithorynque`. -/
def ornithorynqueLiftBPerm : Equiv.Perm (Fin 12) :=
  ⟨![1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11], ![5, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11],
    by decide, by decide⟩

lemma ornithorynqueLiftBPerm_def (s : Fin 12) :
    ornithorynqueLiftBPerm s = ![1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11] s := rfl

/-- `ornithorynqueLiftAPerm` intertwines `FreeGroup.cpAutA` on `ornithorynque`. -/
theorem isAffineIntertwining_ornithorynqueLiftA :
    ornithorynque.IsAffineIntertwining FreeGroup.cpAutA ornithorynqueLiftAPerm := by
  rw [ornithorynque.isAffineIntertwining_iff]; refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [FreeGroup.cpAutA_of_zero, map_mul, freeMonodromyHom_of_zero, freeMonodromyHom_of_one]
    fin_cases s <;> decide
  · rw [FreeGroup.cpAutA_of_one, freeMonodromyHom_of_one]; fin_cases s <;> decide

/-- `ornithorynqueLiftBPerm` intertwines `FreeGroup.cpAutB` on `ornithorynque`. -/
theorem isAffineIntertwining_ornithorynqueLiftB :
    ornithorynque.IsAffineIntertwining FreeGroup.cpAutB ornithorynqueLiftBPerm := by
  rw [ornithorynque.isAffineIntertwining_iff]; refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [FreeGroup.cpAutB_of_zero, freeMonodromyHom_of_zero]; fin_cases s <;> decide
  · rw [FreeGroup.cpAutB_of_one, map_mul, map_inv, freeMonodromyHom_of_one,
      freeMonodromyHom_of_zero]
    fin_cases s <;> decide

/-- Affine lift $\widetilde{A} \in \mathrm{Aff}(M_4)$ of `FreeGroup.cpAutA` fixing
$A_1, A_2, A_3$. -/
def ornithorynqueLiftA : ornithorynque.Aff :=
  ornithorynque.affMk
    ⟨(FreeGroup.cpGenA, ornithorynqueLiftAPerm), isAffineIntertwining_ornithorynqueLiftA⟩

lemma ornithorynqueLiftA_def :
    ornithorynqueLiftA = ornithorynque.affMk
      ⟨(FreeGroup.cpGenA, ornithorynqueLiftAPerm), isAffineIntertwining_ornithorynqueLiftA⟩ := rfl

/-- Affine lift $\widetilde{B} \in \mathrm{Aff}(M_4)$ of `FreeGroup.cpAutB` fixing
$A_1, A_2, A_3$. -/
def ornithorynqueLiftB : ornithorynque.Aff :=
  ornithorynque.affMk
    ⟨(FreeGroup.cpGenB, ornithorynqueLiftBPerm), isAffineIntertwining_ornithorynqueLiftB⟩

lemma ornithorynqueLiftB_def :
    ornithorynqueLiftB = ornithorynque.affMk
      ⟨(FreeGroup.cpGenB, ornithorynqueLiftBPerm), isAffineIntertwining_ornithorynqueLiftB⟩ := rfl

@[simp, grind =] lemma affDerivative_ornithorynqueLiftA :
    ornithorynque.affDerivative ornithorynqueLiftA =
      FreeGroup.specialAutTwoToSL FreeGroup.cpGenA := rfl

@[simp, grind =] lemma affDerivative_ornithorynqueLiftB :
    ornithorynque.affDerivative ornithorynqueLiftB =
      FreeGroup.specialAutTwoToSL FreeGroup.cpGenB := rfl

private lemma liftA_v {s t : Fin 12}
    (h : ornithorynqueVerticesEquiv (ornithorynque.vertexMk
        (ornithorynqueσb (ornithorynqueLiftAPerm s))) =
      ornithorynqueVerticesEquiv (ornithorynque.vertexMk t)) :
    ornithorynque.affVertexHom ornithorynqueLiftA (ornithorynque.vertexMk s) =
      ornithorynque.vertexMk t := ornithorynqueVerticesEquiv.injective <| by
  have hγ : FreeGroup.cpAutA FreeGroup.cornerWordTwo =
      (FreeGroup.of 1)⁻¹ * FreeGroup.cornerWordTwo * ((FreeGroup.of 1)⁻¹)⁻¹ := by
    rw [FreeGroup.cornerWordTwo_def]; simp; group
  rw [ornithorynqueLiftA_def,
    ornithorynque.affVertexHom_affMk_vertexMk _ (γ := (FreeGroup.of 1)⁻¹) hγ]; simpa using h

private lemma liftB_v {s t : Fin 12}
    (h : ornithorynqueVerticesEquiv (ornithorynque.vertexMk
        (ornithorynqueσa⁻¹ (ornithorynqueLiftBPerm s))) =
      ornithorynqueVerticesEquiv (ornithorynque.vertexMk t)) :
    ornithorynque.affVertexHom ornithorynqueLiftB (ornithorynque.vertexMk s) =
      ornithorynque.vertexMk t := ornithorynqueVerticesEquiv.injective <| by
  have hγ : FreeGroup.cpAutB FreeGroup.cornerWordTwo =
      FreeGroup.of 0 * FreeGroup.cornerWordTwo * (FreeGroup.of 0)⁻¹ := by
    rw [FreeGroup.cornerWordTwo_def]; simp; group
  rw [ornithorynqueLiftB_def,
    ornithorynque.affVertexHom_affMk_vertexMk _ (γ := FreeGroup.of 0) hγ]; simpa using h

@[simp, grind =] lemma affVertexHom_liftA_A1 :
    ornithorynque.affVertexHom ornithorynqueLiftA ornithorynqueA1 = ornithorynqueA1 := liftA_v rfl

@[simp, grind =] lemma affVertexHom_liftA_A2 :
    ornithorynque.affVertexHom ornithorynqueLiftA ornithorynqueA2 = ornithorynqueA2 := liftA_v rfl

@[simp, grind =] lemma affVertexHom_liftA_A3 :
    ornithorynque.affVertexHom ornithorynqueLiftA ornithorynqueA3 = ornithorynqueA3 := liftA_v rfl

@[simp, grind =] lemma affVertexHom_liftA_X1 :
    ornithorynque.affVertexHom ornithorynqueLiftA ornithorynqueX1 = ornithorynqueY1 := liftA_v rfl

@[simp, grind =] lemma affVertexHom_liftA_Y1 :
    ornithorynque.affVertexHom ornithorynqueLiftA ornithorynqueY1 = ornithorynqueX1 := liftA_v rfl

@[simp, grind =] lemma affVertexHom_liftA_Z1 :
    ornithorynque.affVertexHom ornithorynqueLiftA ornithorynqueZ1 = ornithorynqueZ1 := liftA_v rfl

@[simp, grind =] lemma affVertexHom_liftB_A1 :
    ornithorynque.affVertexHom ornithorynqueLiftB ornithorynqueA1 = ornithorynqueA1 := liftB_v rfl

@[simp, grind =] lemma affVertexHom_liftB_A2 :
    ornithorynque.affVertexHom ornithorynqueLiftB ornithorynqueA2 = ornithorynqueA2 := liftB_v rfl

@[simp, grind =] lemma affVertexHom_liftB_A3 :
    ornithorynque.affVertexHom ornithorynqueLiftB ornithorynqueA3 = ornithorynqueA3 := liftB_v rfl

@[simp, grind =] lemma affVertexHom_liftB_X1 :
    ornithorynque.affVertexHom ornithorynqueLiftB ornithorynqueX1 = ornithorynqueX1 := liftB_v rfl

@[simp, grind =] lemma affVertexHom_liftB_Y1 :
    ornithorynque.affVertexHom ornithorynqueLiftB ornithorynqueY1 = ornithorynqueZ1 := liftB_v rfl

@[simp, grind =] lemma affVertexHom_liftB_Z1 :
    ornithorynque.affVertexHom ornithorynqueLiftB ornithorynqueZ1 = ornithorynqueY1 := liftB_v rfl

@[simp, grind =] lemma sign_affVertexHom_liftA :
    Equiv.Perm.sign (ornithorynque.affVertexHom ornithorynqueLiftA) = -1 := by
  rw [sign_affVertexHom_eq_of_perm (τ := Equiv.swap (3 : Fin 6) 4)
      (by rw [affVertexHom_liftA_A1]; decide) (by rw [affVertexHom_liftA_A2]; decide)
      (by rw [affVertexHom_liftA_A3]; decide) (by rw [affVertexHom_liftA_X1]; decide)
      (by rw [affVertexHom_liftA_Y1]; decide) (by rw [affVertexHom_liftA_Z1]; decide),
    Equiv.Perm.sign_swap (by decide)]

@[simp, grind =] lemma sign_affVertexHom_liftB :
    Equiv.Perm.sign (ornithorynque.affVertexHom ornithorynqueLiftB) = -1 := by
  rw [sign_affVertexHom_eq_of_perm (τ := Equiv.swap (4 : Fin 6) 5)
      (by rw [affVertexHom_liftB_A1]; decide) (by rw [affVertexHom_liftB_A2]; decide)
      (by rw [affVertexHom_liftB_A3]; decide) (by rw [affVertexHom_liftB_X1]; decide)
      (by rw [affVertexHom_liftB_Y1]; decide) (by rw [affVertexHom_liftB_Z1]; decide),
    Equiv.Perm.sign_swap (by decide)]

private lemma map_affDerivative_closure_eq_top :
    (Subgroup.closure ({ornithorynqueLiftA, ornithorynqueLiftB} : Set ornithorynque.Aff)).map
      ornithorynque.affDerivative = ⊤ := by
  have hsub : Subgroup.closure ({FreeGroup.cpGenA, FreeGroup.cpGenB, FreeGroup.cpGenC} :
      Set FreeGroup.specialAutTwo) ≤
      ((Subgroup.closure ({ornithorynqueLiftA, ornithorynqueLiftB} : Set ornithorynque.Aff)).map
        ornithorynque.affDerivative).comap FreeGroup.specialAutTwoToSL := by
    rw [Subgroup.closure_le]; rintro φ (rfl | rfl | rfl)
    · exact ⟨ornithorynqueLiftA, Subgroup.subset_closure (Set.mem_insert _ _), rfl⟩
    · exact ⟨ornithorynqueLiftB, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), rfl⟩
    · exact ⟨ornithorynqueLiftA, Subgroup.subset_closure (Set.mem_insert _ _),
        Subtype.ext (by simp [FreeGroup.coe_specialAutTwoToSL])⟩
  rw [eq_top_iff]; intro M _
  obtain ⟨φ, rfl⟩ := FreeGroup.specialAutTwoToSL_surjective M
  exact hsub (FreeGroup.closure_cpGen_eq_top ▸ Subgroup.mem_top φ)

/-- The Veech group of the Ornithorynque origami $M_4$ is $\mathrm{SL}_2(\mathbb{Z})$. -/
@[simp, grind =] theorem veechSubgroup_ornithorynque : ornithorynque.veechSubgroup = ⊤ := by
  rw [eq_top_iff, ← map_affDerivative_closure_eq_top, ornithorynque.veechSubgroup_def]
  rintro _ ⟨w, -, rfl⟩; exact ⟨w, rfl⟩

/-- Every $f \in \mathrm{Aff}(M_4)$ decomposes as $f = j_{M_4}(u) \cdot w$ for some
$u \in \mathrm{Aut}(M_4)$ and $w \in \langle \widetilde{A}, \widetilde{B} \rangle$. -/
theorem exists_autToAff_mul_mem_closure_ornithorynque (f : ornithorynque.Aff) :
    ∃ (u : ornithorynque.autSubgroup) (w : ornithorynque.Aff),
      w ∈ Subgroup.closure ({ornithorynqueLiftA, ornithorynqueLiftB} : Set ornithorynque.Aff) ∧
        f = ornithorynque.autToAff u * w := by
  obtain ⟨w, hw, hdw⟩ : ornithorynque.affDerivative f ∈
      (Subgroup.closure ({ornithorynqueLiftA, ornithorynqueLiftB} : Set ornithorynque.Aff)).map
        ornithorynque.affDerivative := map_affDerivative_closure_eq_top ▸ Subgroup.mem_top _
  have hker : f * w⁻¹ ∈ ornithorynque.affDerivative.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hdw, mul_inv_cancel]
  rw [ornithorynque.ker_affDerivative_eq_range_autToAff] at hker
  obtain ⟨u, hu⟩ := hker; exact ⟨u, w, hw, by rw [hu, inv_mul_cancel_right]⟩

private lemma fix_A123_of_mem_closure {w : ornithorynque.Aff}
    (hw : w ∈ Subgroup.closure ({ornithorynqueLiftA, ornithorynqueLiftB} : Set ornithorynque.Aff)) :
    ornithorynque.affVertexHom w ornithorynqueA1 = ornithorynqueA1 ∧
      ornithorynque.affVertexHom w ornithorynqueA2 = ornithorynqueA2 ∧
      ornithorynque.affVertexHom w ornithorynqueA3 = ornithorynqueA3 :=
  Subgroup.closure_induction (p := fun x _ ↦
    ornithorynque.affVertexHom x ornithorynqueA1 = ornithorynqueA1 ∧
      ornithorynque.affVertexHom x ornithorynqueA2 = ornithorynqueA2 ∧
      ornithorynque.affVertexHom x ornithorynqueA3 = ornithorynqueA3)
    (by rintro x (rfl | rfl) <;> simp) (by simp)
    (by rintro x y _ _ ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩; simp [h1, h2, h3, k1, k2, k3])
    (fun x _ ⟨h1, h2, h3⟩ ↦ ⟨by rw [map_inv]; exact Equiv.Perm.inv_eq_iff_eq.mpr h1.symm,
      by rw [map_inv]; exact Equiv.Perm.inv_eq_iff_eq.mpr h2.symm,
      by rw [map_inv]; exact Equiv.Perm.inv_eq_iff_eq.mpr h3.symm⟩) hw

/-- **$A_3$-rigidity theorem** (Matheus–Yoccoz): every $f \in \mathrm{Aff}(M_4)$ fixing $A_3$ lies
in $\langle \widetilde{A}, \widetilde{B} \rangle$ and automatically fixes $A_1$ and $A_2$. -/
theorem ornithorynque_fix_A1_A2_of_fix_A3 {f : ornithorynque.Aff}
    (hf : ornithorynque.affVertexHom f ornithorynqueA3 = ornithorynqueA3) :
    f ∈ Subgroup.closure ({ornithorynqueLiftA, ornithorynqueLiftB} : Set ornithorynque.Aff) ∧
      ornithorynque.affVertexHom f ornithorynqueA1 = ornithorynqueA1 ∧
      ornithorynque.affVertexHom f ornithorynqueA2 = ornithorynqueA2 := by
  obtain ⟨u, w, hw, rfl⟩ := exists_autToAff_mul_mem_closure_ornithorynque f
  obtain ⟨hw1, hw2, hw3⟩ := fix_A123_of_mem_closure hw
  rw [map_mul, Equiv.Perm.mul_apply, hw3] at hf
  rw [autSubgroup_eq_one_of_fix_A3 hf, map_one, one_mul]; exact ⟨hw, hw1, hw2⟩

end VeechGroupAndRigidity

/-! ### 4. Zero-Holonomy Basis, Action Matrices, and 48-Element Representation -/

section ZeroHolonomyAction

private noncomputable def chain1OfInt (K : Type*) [Field K] (c : Fin 12 × Fin 2 → ℤ) :
    ornithorynque.Chain1 K := Finsupp.equivFunOnFinite.symm fun e ↦ (c e : K)

private lemma chain1OfInt_apply (K : Type*) [Field K] (c : Fin 12 × Fin 2 → ℤ)
    (e : Fin 12 × Fin 2) : chain1OfInt K c e = (c e : K) := rfl

private lemma chain1OfInt_sub (K : Type*) [Field K] (c₁ c₂ : Fin 12 × Fin 2 → ℤ) :
    chain1OfInt K c₁ - chain1OfInt K c₂ = chain1OfInt K (fun e ↦ c₁ e - c₂ e) := by
  ext e; simp [chain1OfInt_apply]

private lemma chain1OfInt_sum {ι : Type*} (s : Finset ι) (K : Type*) [Field K]
    (a : ι → ℤ) (f : ι → Fin 12 × Fin 2 → ℤ) :
    ∑ i ∈ s, (a i : K) • chain1OfInt K (f i) =
      chain1OfInt K (fun e ↦ ∑ i ∈ s, a i * f i e) := by
  ext e; simp [chain1OfInt_apply, Finsupp.finsetSum_apply]

private def b1Int (c : Fin 12 × Fin 2 → ℤ) (t : Fin 12) : ℤ :=
  c (ornithorynqueσa⁻¹ t, 0) - c (t, 0) + c (ornithorynqueσb⁻¹ t, 1) - c (t, 1)

private def b2Int (w : Fin 6 → ℤ) (e : Fin 12 × Fin 2) : ℤ :=
  if e.2 = 0 then w (ornithorynqueVerticesEquiv (ornithorynque.vertexMk (ornithorynqueσb⁻¹ e.1))) -
    w (ornithorynqueVerticesEquiv (ornithorynque.vertexMk e.1))
  else w (ornithorynqueVerticesEquiv (ornithorynque.vertexMk e.1)) -
    w (ornithorynqueVerticesEquiv (ornithorynque.vertexMk (ornithorynqueσa⁻¹ e.1)))

private def holInt (c : Fin 12 × Fin 2 → ℤ) (d : Fin 2) : ℤ := ∑ s : Fin 12, c (s, d)

private def interInt (x y : Fin 12 × Fin 2 → ℤ) : ℤ :=
  ∑ s : Fin 12, (x (s, 0) * y (ornithorynqueσb⁻¹ s, 1) - x (s, 1) * y (ornithorynqueσa⁻¹ s, 0))

private lemma chain1OfInt_mem_cycle1 (K : Type*) [Field K] {c : Fin 12 × Fin 2 → ℤ}
    (hc : ∀ t : Fin 12, b1Int c t = 0) : chain1OfInt K c ∈ ornithorynque.Cycle1 K := by
  rw [ornithorynque.mem_cycle1_iff]; ext t
  rw [ornithorynque.boundary1_apply, Finsupp.zero_apply]
  simpa [b1Int, chain1OfInt_apply] using congrArg (Int.cast (R := K)) (hc t)

private lemma chain1OfInt_b2Int_mem_boundary1 (K : Type*) [Field K] (w : Fin 6 → ℤ) :
    chain1OfInt K (b2Int w) ∈ ornithorynque.Boundary1 K := by
  rw [ornithorynque.mem_boundary1_iff]
  refine ⟨Finsupp.equivFunOnFinite.symm fun v ↦ (w (ornithorynqueVerticesEquiv v) : K), ?_⟩
  ext ⟨t, d⟩
  rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
  · rw [ornithorynque.boundary2_apply_zero, chain1OfInt_apply]; simp [b2Int]
  · rw [ornithorynque.boundary2_apply_one, chain1OfInt_apply]; simp [b2Int]

private def pAbInt (s : Fin 12) (e : Fin 12 × Fin 2) : ℤ :=
  (if (s, 1) = e then 1 else 0) + (if (ornithorynqueσb s, 1) = e then 1 else 0) +
    (if (ornithorynqueσb (ornithorynqueσb s), 0) = e then 1 else 0) +
    (if (ornithorynqueσa (ornithorynqueσb (ornithorynqueσb s)), 0) = e then 1 else 0)

private def pAmInt (s : Fin 12) (e : Fin 12 × Fin 2) : ℤ :=
  -(if (ornithorynqueσb⁻¹ s, 1) = e then 1 else 0) -
    (if (ornithorynqueσb⁻¹ (ornithorynqueσb⁻¹ s), 1) = e then 1 else 0) +
    (if (ornithorynqueσb⁻¹ (ornithorynqueσb⁻¹ s), 0) = e then 1 else 0) +
    (if (ornithorynqueσa (ornithorynqueσb⁻¹ (ornithorynqueσb⁻¹ s)), 0) = e then 1 else 0)

private lemma schreierChain_pAb (K : Type*) [Field K] (s : Fin 12) :
    ornithorynque.schreierChain K (FreeGroup.of 0 ^ 2 * FreeGroup.of 1 ^ 2) s =
      chain1OfInt K (pAbInt s) := by
  rw [ornithorynque.schreierChain_mul, sq, sq, ornithorynque.schreierChain_mul,
    ornithorynque.schreierChain_mul]
  simp only [map_mul, freeMonodromyHom_of_zero, freeMonodromyHom_of_one,
    ornithorynque.schreierChain_of, Equiv.Perm.mul_apply, ornithorynque_σa, ornithorynque_σb]
  ext e; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, chain1OfInt_apply, pAbInt,
    Int.cast_add, apply_ite (Int.cast (R := K)), Int.cast_one, Int.cast_zero]; ring

private lemma schreierChain_pAm (K : Type*) [Field K] (s : Fin 12) :
    ornithorynque.schreierChain K (FreeGroup.of 0 ^ 2 * (FreeGroup.of 1)⁻¹ ^ 2) s =
      chain1OfInt K (pAmInt s) := by
  rw [ornithorynque.schreierChain_mul, sq, sq, ornithorynque.schreierChain_mul,
    ornithorynque.schreierChain_mul]
  simp only [ornithorynque.schreierChain_inv, map_mul, map_inv, freeMonodromyHom_of_zero,
    freeMonodromyHom_of_one, ornithorynque.schreierChain_of, Equiv.Perm.mul_apply,
    ornithorynque_σa, ornithorynque_σb]
  ext e; simp only [Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply,
    Finsupp.single_apply, chain1OfInt_apply, pAmInt, Int.cast_add, Int.cast_sub, Int.cast_neg,
    apply_ite (Int.cast (R := K)), Int.cast_one, Int.cast_zero]; ring

private def basisInt : Fin 6 → Fin 12 × Fin 2 → ℤ
  | 0 => fun e ↦ pAbInt 0 e - pAbInt 2 e | 1 => fun e ↦ pAbInt 2 e - pAbInt 4 e
  | 2 => fun e ↦ pAbInt 7 e - pAbInt 9 e | 3 => fun e ↦ pAbInt 9 e - pAbInt 11 e
  | 4 => fun e ↦ pAmInt 1 e - pAmInt 3 e | 5 => fun e ↦ pAmInt 3 e - pAmInt 5 e

private lemma basisInt_cycle : ∀ j : Fin 6, ∀ t : Fin 12, b1Int (basisInt j) t = 0 := by decide

private lemma basisInt_hol : ∀ j : Fin 6, ∀ d : Fin 2, holInt (basisInt j) d = 0 := by decide

/-- Explicit $6$-element integer cycle family in `ornithorynque.Chain1 K` built from differences of
Schreier cycles $c_{M_4}(a^2 b^2, s)$ and $c_{M_4}(a^2 b^{-2}, s)$. -/
noncomputable def ornithorynqueH0Chain (K : Type*) [Field K] : Fin 6 → ornithorynque.Chain1 K :=
  let pAb := ornithorynque.schreierChain K (FreeGroup.of 0 ^ 2 * FreeGroup.of 1 ^ 2)
  let pAm := ornithorynque.schreierChain K (FreeGroup.of 0 ^ 2 * (FreeGroup.of 1)⁻¹ ^ 2)
  ![pAb 0 - pAb 2, pAb 2 - pAb 4, pAb 7 - pAb 9, pAb 9 - pAb 11, pAm 1 - pAm 3, pAm 3 - pAm 5]

lemma ornithorynqueH0Chain_def (K : Type*) [Field K] :
    ornithorynqueH0Chain K =
      let pAb := ornithorynque.schreierChain K (FreeGroup.of 0 ^ 2 * FreeGroup.of 1 ^ 2)
      let pAm := ornithorynque.schreierChain K (FreeGroup.of 0 ^ 2 * (FreeGroup.of 1)⁻¹ ^ 2)
      ![pAb 0 - pAb 2, pAb 2 - pAb 4, pAb 7 - pAb 9, pAb 9 - pAb 11,
        pAm 1 - pAm 3, pAm 3 - pAm 5] := rfl

private lemma h0Chain_eq_chain1OfInt (K : Type*) [Field K] (j : Fin 6) :
    ornithorynqueH0Chain K j = chain1OfInt K (basisInt j) := by
  fin_cases j <;>
    simp only [ornithorynqueH0Chain, schreierChain_pAb, schreierChain_pAm, chain1OfInt_sub] <;>
    rfl

/-- Every cycle `ornithorynqueH0Chain K j` lies in `ornithorynque.Cycle1 K`. -/
theorem ornithorynqueH0Chain_mem_cycle1 (K : Type*) [Field K] (j : Fin 6) :
    ornithorynqueH0Chain K j ∈ ornithorynque.Cycle1 K := by
  rw [h0Chain_eq_chain1OfInt]; exact chain1OfInt_mem_cycle1 K (basisInt_cycle j)

/-- Explicit $6$-element integer homology basis of $H_1^{(0)}(M_4; K)$ represented by
`ornithorynqueH0Chain K`. -/
noncomputable def ornithorynqueH0Basis (K : Type*) [Field K] (j : Fin 6) :
    ornithorynque.Homology1 K :=
  ornithorynque.homologyMk K ⟨ornithorynqueH0Chain K j, ornithorynqueH0Chain_mem_cycle1 K j⟩

lemma ornithorynqueH0Basis_def (K : Type*) [Field K] (j : Fin 6) :
    ornithorynqueH0Basis K j =
      ornithorynque.homologyMk K
        ⟨ornithorynqueH0Chain K j, ornithorynqueH0Chain_mem_cycle1 K j⟩ := rfl

private lemma ornithorynqueH0Basis_eq_mk (K : Type*) [Field K] (j : Fin 6) :
    ornithorynqueH0Basis K j =
      ornithorynque.homologyMk K ⟨chain1OfInt K (basisInt j),
        chain1OfInt_mem_cycle1 K (basisInt_cycle j)⟩ := by
  rw [ornithorynqueH0Basis_def]; congr 1; exact Subtype.ext (h0Chain_eq_chain1OfInt K j)

/-- Every basis class `ornithorynqueH0Basis K j` lies in `ornithorynque.zeroHolonomySubmodule K`. -/
theorem ornithorynqueH0Basis_mem_zeroHolonomy (K : Type*) [Field K] (j : Fin 6) :
    ornithorynqueH0Basis K j ∈ ornithorynque.zeroHolonomySubmodule K := by
  rw [ornithorynque.mem_zeroHolonomySubmodule_iff, ornithorynqueH0Basis_eq_mk]; ext d
  rw [ornithorynque.holonomyMap_homologyMk_apply_fintype, Pi.zero_apply]
  simpa [chain1OfInt_apply, holInt] using congrArg (Int.cast (R := K)) (basisInt_hol j d)

private def gramAdj : Fin 6 → Fin 6 → ℤ :=
  ![![0, 1, -1, -1, -1, -2], ![-1, 0, -1, 0, 1, -1], ![1, 1, 0, -1, -1, 1],
    ![1, 0, 1, 0, 1, 2], ![1, -1, 1, -1, 0, 3], ![2, 1, -1, -2, -3, 0]]

private lemma gramAdj_mul_gram :
    ∀ k j : Fin 6, ∑ i : Fin 6, gramAdj k i * interInt (basisInt i) (basisInt j) =
      if k = j then 3 else 0 := by decide

/-- Over any characteristic-zero field $K$, `ornithorynqueH0Basis K` is linearly independent. -/
theorem linearIndependent_ornithorynqueH0Basis (K : Type*) [Field K] [CharZero K] :
    LinearIndependent K (ornithorynqueH0Basis K) := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hpair : ∀ i : Fin 6,
      ∑ j : Fin 6, (interInt (basisInt i) (basisInt j) : K) * c j = 0 := fun i ↦ by
    have h0 := congrArg (ornithorynque.intersectionForm K (ornithorynqueH0Basis K i)) hc
    rw [map_zero, map_sum] at h0
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h0
    rw [map_smul, smul_eq_mul, mul_comm, ornithorynqueH0Basis_eq_mk, ornithorynqueH0Basis_eq_mk,
      ornithorynque.intersectionForm_homologyMk,
      ornithorynque.chainIntersectionPairing_apply_fintype]
    simp [chain1OfInt_apply, interInt]
  have hrearr : ∑ j : Fin 6,
      (∑ i : Fin 6, (gramAdj k i : K) * (interInt (basisInt i) (basisInt j) : K)) * c j = 0 := by
    calc _ = ∑ i : Fin 6, (gramAdj k i : K) *
            ∑ j : Fin 6, (interInt (basisInt i) (basisInt j) : K) * c j := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hpair i, mul_zero]
  have hstep : ∀ j, ∑ i, (gramAdj k i : K) * (interInt (basisInt i) (basisInt j) : K) =
      if k = j then (3 : K) else 0 := fun j ↦ by
    simpa [apply_ite (Int.cast (R := K))] using congrArg (Int.cast (R := K)) (gramAdj_mul_gram k j)
  simp_rw [hstep] at hrearr; simpa [Finset.sum_ite_eq] using hrearr

/-- Over any characteristic-zero field $K$, `ornithorynqueH0Basis K` spans
`ornithorynque.zeroHolonomySubmodule K`. -/
theorem span_ornithorynqueH0Basis_eq_zeroHolonomy (K : Type*) [Field K] [CharZero K] :
    Submodule.span K (Set.range (ornithorynqueH0Basis K)) =
      ornithorynque.zeroHolonomySubmodule K := by
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact ornithorynqueH0Basis_mem_zeroHolonomy K j))
    ?_
  rw [finrank_span_eq_card (linearIndependent_ornithorynqueH0Basis K), Fintype.card_fin,
    ornithorynque.finrank_zeroHolonomySubmodule K isConnected_ornithorynque, genus_ornithorynque]

private def affAInt (c : Fin 12 × Fin 2 → ℤ) (e : Fin 12 × Fin 2) : ℤ :=
  if e.2 = 0 then c (ornithorynqueLiftAPerm⁻¹ (ornithorynqueσb⁻¹ e.1), 0)
  else c (ornithorynqueLiftAPerm⁻¹ e.1, 0) + c (ornithorynqueLiftAPerm⁻¹ e.1, 1)

private def affBInt (c : Fin 12 × Fin 2 → ℤ) (e : Fin 12 × Fin 2) : ℤ :=
  if e.2 = 0 then c (ornithorynqueLiftBPerm⁻¹ e.1, 0) -
    c (ornithorynqueLiftBPerm⁻¹ (ornithorynqueσa e.1), 1)
  else c (ornithorynqueLiftBPerm⁻¹ (ornithorynqueσa e.1), 1)

private def affZInt (c : Fin 12 × Fin 2 → ℤ) (e : Fin 12 × Fin 2) : ℤ :=
  c (ornithorynqueAutGenPerm⁻¹ e.1, e.2)

private lemma perm_apply_eq_iff (σ : Equiv.Perm (Fin 12)) (s t : Fin 12) :
    σ s = t ↔ s = σ⁻¹ t :=
  ⟨fun h ↦ by rw [← h, Equiv.Perm.inv_def, σ.symm_apply_apply],
   fun h ↦ by rw [h, Equiv.Perm.inv_def, σ.apply_symm_apply]⟩

private lemma affLiftChainMap_liftA_chain1OfInt (K : Type*) [Field K] (c : Fin 12 × Fin 2 → ℤ) :
    ornithorynque.affLiftChainMap K
      ⟨(FreeGroup.cpGenA, ornithorynqueLiftAPerm), isAffineIntertwining_ornithorynqueLiftA⟩
      (chain1OfInt K c) = chain1OfInt K (affAInt c) := by
  ext ⟨t, d⟩
  have hlin : (Finsupp.lapply (R := K) (t, d)).comp (ornithorynque.affLiftChainMap K
      ⟨(FreeGroup.cpGenA, ornithorynqueLiftAPerm), isAffineIntertwining_ornithorynqueLiftA⟩) =
      if d = 0 then Finsupp.lapply (R := K) (ornithorynqueLiftAPerm⁻¹ (ornithorynqueσb⁻¹ t), 0)
      else Finsupp.lapply (R := K) (ornithorynqueLiftAPerm⁻¹ t, 0) +
        Finsupp.lapply (R := K) (ornithorynqueLiftAPerm⁻¹ t, 1) :=
    Finsupp.lhom_ext' fun ⟨s, k⟩ ↦ LinearMap.ext fun r ↦ by
      rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
        simp [FreeGroup.cpAutA_of_zero, FreeGroup.cpAutA_of_one, ornithorynque.schreierChain_mul,
          Finsupp.single_apply, perm_apply_eq_iff, -ornithorynqueσa_inv_apply,
          -ornithorynqueσb_inv_apply]
  rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl <;>
    simpa [affAInt, chain1OfInt_apply] using LinearMap.congr_fun hlin (chain1OfInt K c)

private lemma affLiftChainMap_liftB_chain1OfInt (K : Type*) [Field K] (c : Fin 12 × Fin 2 → ℤ) :
    ornithorynque.affLiftChainMap K
      ⟨(FreeGroup.cpGenB, ornithorynqueLiftBPerm), isAffineIntertwining_ornithorynqueLiftB⟩
      (chain1OfInt K c) = chain1OfInt K (affBInt c) := by
  ext ⟨t, d⟩
  have hlin : (Finsupp.lapply (R := K) (t, d)).comp (ornithorynque.affLiftChainMap K
      ⟨(FreeGroup.cpGenB, ornithorynqueLiftBPerm), isAffineIntertwining_ornithorynqueLiftB⟩) =
      if d = 0 then Finsupp.lapply (R := K) (ornithorynqueLiftBPerm⁻¹ t, 0) -
        Finsupp.lapply (R := K) (ornithorynqueLiftBPerm⁻¹ (ornithorynqueσa t), 1)
      else Finsupp.lapply (R := K) (ornithorynqueLiftBPerm⁻¹ (ornithorynqueσa t), 1) :=
    Finsupp.lhom_ext' fun ⟨s, k⟩ ↦ LinearMap.ext fun r ↦ by
      rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
        simp [FreeGroup.cpAutB_of_zero, FreeGroup.cpAutB_of_one, ornithorynque.schreierChain_mul,
          ornithorynque.schreierChain_inv, Finsupp.single_apply, perm_apply_eq_iff,
          -ornithorynqueσa_inv_apply, -ornithorynqueσb_inv_apply]
  rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl <;>
    simpa [affBInt, chain1OfInt_apply] using LinearMap.congr_fun hlin (chain1OfInt K c)

private lemma affLiftChainMap_autGen_chain1OfInt (K : Type*) [Field K] (c : Fin 12 × Fin 2 → ℤ) :
    ornithorynque.affLiftChainMap K
      ⟨(1, ornithorynqueAutGenPerm),
        (ornithorynque.isAffineIntertwining_one_left_iff _).mpr
          isTranslationAut_ornithorynqueAutGenPerm⟩
      (chain1OfInt K c) = chain1OfInt K (affZInt c) := by
  ext ⟨t, d⟩
  have hlin : (Finsupp.lapply (R := K) (t, d)).comp (ornithorynque.affLiftChainMap K
      ⟨(1, ornithorynqueAutGenPerm), (ornithorynque.isAffineIntertwining_one_left_iff _).mpr
        isTranslationAut_ornithorynqueAutGenPerm⟩) =
      Finsupp.lapply (R := K) (ornithorynqueAutGenPerm⁻¹ t, d) :=
    Finsupp.lhom_ext' fun ⟨s, k⟩ ↦ LinearMap.ext fun r ↦ by
      simp [Finsupp.single_apply, perm_apply_eq_iff]
  simpa [affZInt, chain1OfInt_apply] using LinearMap.congr_fun hlin (chain1OfInt K c)

/-- $6 \times 6$ integer action matrix of `ornithorynqueLiftA` in `ornithorynqueH0Basis`. -/
def ornithorynqueMatA : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![![1, -1, 0, 0, 0, -1], ![1, 0, 0, 0, 1, -1], ![-1, 1, 0, 0, -1, 1],
    ![0, 1, 0, 0, 0, 1], ![-1, 1, 0, -1, 0, 1], ![-1, 0, -1, 0, -1, 1]]

lemma ornithorynqueMatA_def : ornithorynqueMatA =
    Matrix.of ![![1, -1, 0, 0, 0, -1], ![1, 0, 0, 0, 1, -1], ![-1, 1, 0, 0, -1, 1],
      ![0, 1, 0, 0, 0, 1], ![-1, 1, 0, -1, 0, 1], ![-1, 0, -1, 0, -1, 1]] := rfl

/-- $6 \times 6$ integer action matrix of `ornithorynqueLiftB` in `ornithorynqueH0Basis`. -/
def ornithorynqueMatB : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![![0, 0, 0, -1, 1, -1], ![0, 0, -1, 0, 1, 0], ![0, 1, 1, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 1, 1, -1, 0, 0]]

lemma ornithorynqueMatB_def : ornithorynqueMatB =
    Matrix.of ![![0, 0, 0, -1, 1, -1], ![0, 0, -1, 0, 1, 0], ![0, 1, 1, 0, 0, 0],
      ![1, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 1, 1, -1, 0, 0]] := rfl

/-- $6 \times 6$ integer action matrix of `ornithorynqueAutGen` in `ornithorynqueH0Basis`. -/
def ornithorynqueMatZ : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![![0, -1, 0, 0, 0, 0], ![1, -1, 0, 0, 0, 0], ![0, 0, -1, 1, 0, 0],
    ![0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 1, -1]]

lemma ornithorynqueMatZ_def : ornithorynqueMatZ =
    Matrix.of ![![0, -1, 0, 0, 0, 0], ![1, -1, 0, 0, 0, 0], ![0, 0, -1, 1, 0, 0],
      ![0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 1, -1]] := rfl

private def witA : Fin 6 → Fin 6 → ℤ :=
  ![![1, -1, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0], ![1, -1, 0, 0, 0, 0],
    ![0, 1, -1, 0, 0, 0], ![1, -1, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0]]

private def witB : Fin 6 → Fin 6 → ℤ :=
  ![![0, -1, 1, 0, 0, 0], ![-1, 1, 0, 0, 0, 0], ![-1, 1, 0, 0, 0, 0],
    ![0, -1, 1, 0, 0, 0], ![1, 0, -1, 0, 0, 0], ![0, -1, 1, 0, 0, 0]]

private lemma affHomologyRep_affMk_basis_of_rel (K : Type*) [Field K]
    (g : ornithorynque.AffineLiftSubgroup) (affInt : (Fin 12 × Fin 2 → ℤ) → Fin 12 × Fin 2 → ℤ)
    (M : Matrix (Fin 6) (Fin 6) ℤ) (wit : Fin 6 → Fin 6 → ℤ)
    (hchain : ∀ c, ornithorynque.affLiftChainMap K g (chain1OfInt K c) = chain1OfInt K (affInt c))
    (hrel : ∀ j s d, affInt (basisInt j) (s, d) - ∑ i : Fin 6, M i j * basisInt i (s, d) =
      b2Int (wit j) (s, d))
    (j : Fin 6) :
    ornithorynque.affHomologyRep K (ornithorynque.affMk g) (ornithorynqueH0Basis K j) =
      ∑ i : Fin 6, (M i j : K) • ornithorynqueH0Basis K i := by
  simp_rw [ornithorynqueH0Basis_eq_mk, ornithorynque.affHomologyRep_affMk_homologyMk,
    ← map_smul, ← map_sum]
  rw [ornithorynque.homologyMk_eq_iff, ← ornithorynque.mem_boundary1_iff]
  have hsub : ornithorynque.affLiftChainMap K g (chain1OfInt K (basisInt j)) -
      ∑ i : Fin 6, (M i j : K) • chain1OfInt K (basisInt i) = chain1OfInt K (b2Int (wit j)) := by
    rw [hchain, chain1OfInt_sum, chain1OfInt_sub]; ext ⟨s, d⟩
    simpa [chain1OfInt_apply] using congrArg (Int.cast (R := K)) (hrel j s d)
  simpa [Submodule.coe_sum, Submodule.coe_smul, hsub] using
    chain1OfInt_b2Int_mem_boundary1 K (wit j)

/-- Action of `ornithorynqueLiftA` on `ornithorynqueH0Basis K` is given by `ornithorynqueMatA`. -/
theorem affHomologyRep_liftA_basis (K : Type*) [Field K] (j : Fin 6) :
    ornithorynque.affHomologyRep K ornithorynqueLiftA (ornithorynqueH0Basis K j) =
      ∑ i : Fin 6, (ornithorynqueMatA i j : K) • ornithorynqueH0Basis K i :=
  affHomologyRep_affMk_basis_of_rel K _ affAInt ornithorynqueMatA witA
    (affLiftChainMap_liftA_chain1OfInt K) (by decide) j

/-- Action of `ornithorynqueLiftB` on `ornithorynqueH0Basis K` is given by `ornithorynqueMatB`. -/
theorem affHomologyRep_liftB_basis (K : Type*) [Field K] (j : Fin 6) :
    ornithorynque.affHomologyRep K ornithorynqueLiftB (ornithorynqueH0Basis K j) =
      ∑ i : Fin 6, (ornithorynqueMatB i j : K) • ornithorynqueH0Basis K i :=
  affHomologyRep_affMk_basis_of_rel K _ affBInt ornithorynqueMatB witB
    (affLiftChainMap_liftB_chain1OfInt K) (by decide) j

/-- Action of `ornithorynqueAutGen` on `ornithorynqueH0Basis K` is given by `ornithorynqueMatZ`. -/
theorem affHomologyRep_autGen_basis (K : Type*) [Field K] (j : Fin 6) :
    ornithorynque.affHomologyRep K (ornithorynque.autToAff ornithorynqueAutGen)
      (ornithorynqueH0Basis K j) =
      ∑ i : Fin 6, (ornithorynqueMatZ i j : K) • ornithorynqueH0Basis K i :=
  affHomologyRep_affMk_basis_of_rel K _ affZInt ornithorynqueMatZ (fun _ _ ↦ 0)
    (affLiftChainMap_autGen_chain1OfInt K) (by decide) j

private def ActsByMat (K : Type*) [Field K] (f : ornithorynque.Aff)
    (M : Matrix (Fin 6) (Fin 6) ℤ) : Prop :=
  ∀ j : Fin 6, ornithorynque.affHomologyRep K f (ornithorynqueH0Basis K j) =
    ∑ i : Fin 6, (M i j : K) • ornithorynqueH0Basis K i

private lemma actsByMat_one (K : Type*) [Field K] :
    ActsByMat K 1 (1 : Matrix (Fin 6) (Fin 6) ℤ) := fun j ↦ by simp [Matrix.one_apply]

private lemma sum_mat_smul {K : Type*} [Field K] (M₁ M₂ : Matrix (Fin 6) (Fin 6) ℤ)
    (v : Fin 6 → ornithorynque.Homology1 K) (j : Fin 6) :
    ∑ k : Fin 6, (M₂ k j : K) • ∑ i : Fin 6, (M₁ i k : K) • v i =
      ∑ i : Fin 6, ((M₁ * M₂) i j : K) • v i := by
  calc _ = ∑ k : Fin 6, ∑ i : Fin 6, ((M₂ k j : K) * (M₁ i k : K)) • v i :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
    _ = ∑ i : Fin 6, ∑ k : Fin 6, ((M₂ k j : K) * (M₁ i k : K)) • v i := Finset.sum_comm
    _ = ∑ i : Fin 6, ((M₁ * M₂) i j : K) • v i := Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_smul, Matrix.mul_apply, Int.cast_sum]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [Int.cast_mul, mul_comm]

private lemma actsByMat_mul {K : Type*} [Field K] {f₁ f₂ : ornithorynque.Aff}
    {M₁ M₂ : Matrix (Fin 6) (Fin 6) ℤ} (h₁ : ActsByMat K f₁ M₁) (h₂ : ActsByMat K f₂ M₂) :
    ActsByMat K (f₁ * f₂) (M₁ * M₂) := fun j ↦ by
  rw [map_mul]; change ornithorynque.affHomologyRep K f₁
      (ornithorynque.affHomologyRep K f₂ (ornithorynqueH0Basis K j)) = _
  rw [h₂ j, map_sum, ← sum_mat_smul M₁ M₂ (ornithorynqueH0Basis K) j]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, h₁ k]

private lemma actsByMat_inv_of_mul_eq_one {K : Type*} [Field K] {f : ornithorynque.Aff}
    {M N : Matrix (Fin 6) (Fin 6) ℤ} (hf : ActsByMat K f M) (hNM : N * M = 1) :
    ActsByMat K f⁻¹ N := fun j ↦ (ornithorynque.affHomologyRep K f).injective <| by
  have hcancel : ornithorynque.affHomologyRep K f
      (ornithorynque.affHomologyRep K f⁻¹ (ornithorynqueH0Basis K j)) = ornithorynqueH0Basis K j :=
    by change (ornithorynque.affHomologyRep K f * ornithorynque.affHomologyRep K f⁻¹) _ = _
       rw [← map_mul, mul_inv_cancel, map_one]; rfl
  rw [hcancel, map_sum]
  calc _ = ∑ i : Fin 6, ((1 : Matrix (Fin 6) (Fin 6) ℤ) i j : K) • ornithorynqueH0Basis K i := by
        simp [Matrix.one_apply]
    _ = ∑ i : Fin 6, ((M * N) i j : K) • ornithorynqueH0Basis K i := by rw [mul_eq_one_comm.mp hNM]
    _ = ∑ k : Fin 6, (N k j : K) • ∑ i : Fin 6, (M i k : K) • ornithorynqueH0Basis K i :=
        (sum_mat_smul M N (ornithorynqueH0Basis K) j).symm
    _ = _ := Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hf k]

private lemma actsByMat_trivial_iff {K : Type*} [Field K] [CharZero K] {f : ornithorynque.Aff}
    {M : Matrix (Fin 6) (Fin 6) ℤ} (hf : ActsByMat K f M) :
    (∀ β ∈ ornithorynque.zeroHolonomySubmodule K, ornithorynque.affHomologyRep K f β = β) ↔
      M = 1 := by
  refine ⟨fun htriv ↦ Matrix.ext fun i j ↦ ?_, fun hM β hβ ↦ ?_⟩
  · have hbj := htriv (ornithorynqueH0Basis K j) (ornithorynqueH0Basis_mem_zeroHolonomy K j)
    rw [hf j] at hbj
    have hdiff : ∑ k : Fin 6,
        ((M k j - (1 : Matrix (Fin 6) (Fin 6) ℤ) k j : ℤ) : K) • ornithorynqueH0Basis K k = 0 := by
      simp only [Int.cast_sub, sub_smul, Finset.sum_sub_distrib, hbj]
      rw [show ∑ k : Fin 6, ((1 : Matrix (Fin 6) (Fin 6) ℤ) k j : K) • ornithorynqueH0Basis K k =
          ornithorynqueH0Basis K j by simp [Matrix.one_apply], sub_self]
    exact sub_eq_zero.mp (Int.cast_injective (α := K) (by
      simpa using Fintype.linearIndependent_iff.mp (linearIndependent_ornithorynqueH0Basis K)
        _ hdiff i))
  · subst hM; rw [← span_ornithorynqueH0Basis_eq_zeroHolonomy K] at hβ
    refine Submodule.span_induction ?_ (map_zero _) (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy])
      (fun a x _ hx ↦ by rw [map_smul, hx]) hβ
    rintro _ ⟨j, rfl⟩; rw [hf j]; simp [Matrix.one_apply]

/-! #### 48-Element Parametrization of $\langle \widetilde{A}, \widetilde{B} \rangle$ -/

private def sl3Rep : Fin 12 → ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  ![(1, 0, 0, 1), (0, 1, 2, 0), (0, 1, 2, 1), (0, 1, 2, 2), (1, 0, 1, 1), (1, 0, 2, 1),
    (1, 1, 0, 1), (1, 1, 1, 2), (1, 1, 2, 0), (1, 2, 0, 1), (1, 2, 1, 0), (1, 2, 2, 2)]

private def sl3Neg (t : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  (-t.1, -t.2.1, -t.2.2.1, -t.2.2.2)

private def sl3Tuple (p : Fin 12 × Bool) : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  if p.2 then sl3Neg (sl3Rep p.1) else sl3Rep p.1

private def sl3OfTuple (t : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : Fin 12 × Bool :=
  (List.finRange 12).foldl
    (fun acc k ↦ if sl3Rep k = t then (k, false) else if sl3Neg (sl3Rep k) = t then (k, true)
      else acc) (0, false)

private def sl3ActA (p : Fin 12 × Bool) : Fin 12 × Bool :=
  ((![4, 2, 3, 1, 5, 0, 7, 8, 6, 10, 11, 9] : Fin 12 → Fin 12) p.1, p.2)

private def sl3ActB (p : Fin 12 × Bool) : Fin 12 × Bool :=
  let q := (![(9, false), (8, false), (5, false), (11, false), (3, true), (7, true),
    (0, false), (2, true), (10, true), (6, false), (1, true), (4, true)] :
    Fin 12 → Fin 12 × Bool) p.1
  (q.1, xor q.2 p.2)

private def sl3MulTuple (x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
    x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

private lemma sl3Tuple_ofTuple_of_det :
    ∀ t : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1 → sl3Tuple (sl3OfTuple t) = t := by decide

private lemma sl3OfTuple_tuple : ∀ p : Fin 12 × Bool, sl3OfTuple (sl3Tuple p) = p := by decide

private lemma sl3MulTuple_A :
    ∀ p : Fin 12 × Bool, sl3MulTuple (1, 0, 1, 1) (sl3Tuple p) = sl3Tuple (sl3ActA p) := by decide

private lemma sl3MulTuple_B :
    ∀ p : Fin 12 × Bool, sl3MulTuple (1, 2, 0, 1) (sl3Tuple p) = sl3Tuple (sl3ActB p) := by decide

private lemma sl3ActA_cube : ∀ p : Fin 12 × Bool, sl3ActA (sl3ActA (sl3ActA p)) = p := by decide

private lemma sl3ActB_cube : ∀ p : Fin 12 × Bool, sl3ActB (sl3ActB (sl3ActB p)) = p := by decide

private def sl3Code (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Fin 12 × Bool :=
  sl3OfTuple ((A.1 0 0 : ZMod 3), (A.1 0 1 : ZMod 3), (A.1 1 0 : ZMod 3), (A.1 1 1 : ZMod 3))

private lemma sl3Tuple_sl3Code (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    sl3Tuple (sl3Code A) =
      ((A.1 0 0 : ZMod 3), (A.1 0 1 : ZMod 3), (A.1 1 0 : ZMod 3), (A.1 1 1 : ZMod 3)) := by
  apply sl3Tuple_ofTuple_of_det
  have hdet : (A.1.det : ZMod 3) = 1 := by rw [A.2, Int.cast_one]
  rw [Matrix.det_fin_two] at hdet; simpa using hdet

private lemma sl3Code_eq_zero_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    sl3Code A = (0, false) ↔ A ∈ CongruenceSubgroup.Gamma 3 := by
  rw [CongruenceSubgroup.Gamma_mem]
  refine ⟨fun h ↦ ?_, fun ⟨h00, h01, h10, h11⟩ ↦ by
    change sl3OfTuple ((A.1 0 0 : ZMod 3), (A.1 0 1 : ZMod 3), (A.1 1 0 : ZMod 3),
      (A.1 1 1 : ZMod 3)) = _; rw [h00, h01, h10, h11]; rfl⟩
  have ht := sl3Tuple_sl3Code A; rw [h] at ht
  change ((1 : ZMod 3), (0 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) = _ at ht
  rcases Prod.mk.inj ht with ⟨h00, hr1⟩; rcases Prod.mk.inj hr1 with ⟨h01, hr2⟩
  rcases Prod.mk.inj hr2 with ⟨h10, h11⟩; exact ⟨h00.symm, h01.symm, h10.symm, h11.symm⟩

private lemma sl3Code_mul_liftA (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    sl3Code (ornithorynque.affDerivative ornithorynqueLiftA * A) = sl3ActA (sl3Code A) := by
  rw [← sl3OfTuple_tuple (sl3ActA (sl3Code A)), ← sl3MulTuple_A, sl3Tuple_sl3Code]
  change sl3OfTuple _ = sl3OfTuple _; congr 1
  have hA : (ornithorynque.affDerivative ornithorynqueLiftA).1 = Matrix.of ![![1, 0], ![1, 1]] := by
    rw [affDerivative_ornithorynqueLiftA, FreeGroup.coe_specialAutTwoToSL, FreeGroup.coe_cpGenA,
      FreeGroup.abMatrixTwo_cpAutA]
  simp only [sl3MulTuple, Matrix.SpecialLinearGroup.coe_mul, hA, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Int.cast_add, one_mul, zero_mul, add_zero]

private lemma sl3Code_mul_liftB (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    sl3Code (ornithorynque.affDerivative ornithorynqueLiftB * A) = sl3ActB (sl3Code A) := by
  rw [← sl3OfTuple_tuple (sl3ActB (sl3Code A)), ← sl3MulTuple_B, sl3Tuple_sl3Code]
  change sl3OfTuple _ = sl3OfTuple _; congr 1
  have hB : (ornithorynque.affDerivative ornithorynqueLiftB).1 =
      Matrix.of ![![1, -1], ![0, 1]] := by
    rw [affDerivative_ornithorynqueLiftB, FreeGroup.coe_specialAutTwoToSL, FreeGroup.coe_cpGenB,
      FreeGroup.abMatrixTwo_cpAutB]
  have hm1 : (2 : ZMod 3) = -1 := by decide
  simp only [sl3MulTuple, Matrix.SpecialLinearGroup.coe_mul, hB, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_neg, hm1, one_mul, zero_mul, zero_add]

private lemma sl3Code_mul_inv_of_cube {G : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    {act : Fin 12 × Bool → Fin 12 × Bool} (hmul : ∀ X, sl3Code (G * X) = act (sl3Code X))
    (hcube : ∀ p, act (act (act p)) = p) (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    sl3Code (G⁻¹ * A) = act (act (sl3Code A)) := by
  have h := hmul (G⁻¹ * A); rw [← mul_assoc, mul_inv_cancel, one_mul] at h
  simpa [hcube] using (congrArg (fun p ↦ act (act p)) h).symm

private def matSign : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![![0, 0, 1, 0, -1, 0], ![0, 0, 1, -1, 0, -1], ![1, 0, 0, 0, 1, 0],
    ![1, -1, 0, 0, 1, -1], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]

private def matHalf : Fin 12 → Matrix (Fin 6) (Fin 6) ℤ
  | 0 => Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]
  | 1 => Matrix.of ![![0, 0, -1, 0, 0, 0], ![0, 0, -1, 1, 0, 0], ![0, 0, 1, 0, -1, 0],
      ![0, 0, 0, 1, -1, 1], ![1, 0, 1, 0, 0, 0], ![0, 1, 1, -1, 0, 0]]
  | 2 => Matrix.of ![![-1, 0, -1, 1, -1, 1], ![0, -1, 0, 1, -1, 0], ![0, 0, 0, -1, 1, -1],
      ![0, 0, 1, -1, 0, -1], ![0, 1, 1, -1, 1, -1], ![-1, 1, 0, -1, 1, 0]]
  | 3 => Matrix.of ![![0, -1, 0, 0, -1, 0], ![1, -1, 0, 0, 0, -1], ![0, 0, -1, 1, 0, 1],
      ![0, 0, -1, 0, 1, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]
  | 4 => Matrix.of ![![0, 0, 0, 1, -1, 0], ![0, 0, 1, 0, 0, -1], ![0, 0, 0, -1, 0, 0],
      ![0, 0, 1, -1, 0, 0], ![-1, 1, 0, -1, 0, 1], ![-1, 0, -1, 0, -1, 1]]
  | 5 => Matrix.of ![![1, -1, 1, 0, 0, -1], ![1, 0, 1, -1, 1, -1], ![0, 0, -1, 1, 0, 0],
      ![0, 0, -1, 0, 0, 0], ![-1, 0, -1, 0, 0, 0], ![0, -1, -1, 1, 0, 0]]
  | 6 => Matrix.of ![![0, -1, 0, 0, 0, 0], ![1, -1, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 0],
      ![1, 0, 0, 0, 1, -1], ![0, 1, 1, -1, 1, -1], ![-1, 1, 0, -1, 1, 0]]
  | 7 => Matrix.of ![![1, -1, -1, 1, 0, 0], ![1, 0, 0, 1, 0, 0], ![-1, 0, 0, 0, -1, 1],
      ![-1, 1, 0, 0, 0, 1], ![-1, 1, 0, -1, 0, 1], ![-1, 0, -1, 0, -1, 1]]
  | 8 => Matrix.of ![![0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0], ![1, -1, 0, 0, 0, -1],
      ![0, -1, 0, 0, -1, 0], ![0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, -1]]
  | 9 => Matrix.of ![![-1, 1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0], ![1, 0, 1, -1, 1, -1],
      ![1, -1, 1, 0, 0, -1], ![1, 0, 1, 0, 0, 0], ![0, 1, 1, -1, 0, 0]]
  | 10 => Matrix.of ![![0, -1, 0, 0, 0, -1], ![1, -1, 0, 0, 1, -1], ![-1, 1, -1, 0, 0, 1],
      ![0, 1, 0, -1, 1, 0], ![-1, 1, 0, -1, 0, 1], ![-1, 0, -1, 0, -1, 1]]
  | 11 => Matrix.of ![![1, 0, 0, 0, 1, -1], ![0, 1, 0, 0, 1, 0], ![0, -1, 0, 1, -1, 0],
      ![-1, 0, -1, 1, -1, 1], ![0, -1, -1, 1, -1, 1], ![1, -1, 0, 1, -1, 0]]

private def matOfSL3Sign (p : Fin 12 × Bool) (b : Bool) : Matrix (Fin 6) (Fin 6) ℤ :=
  let base := if xor p.2 b then matSign * matHalf p.1 else matHalf p.1
  if p.2 then -base else base

private lemma matA_mul_matOfSL3Sign :
    ∀ p : Fin 12 × Bool, ∀ b : Bool,
      ornithorynqueMatA * matOfSL3Sign p b = matOfSL3Sign (sl3ActA p) (!b) := by decide

private lemma matB_mul_matOfSL3Sign :
    ∀ p : Fin 12 × Bool, ∀ b : Bool,
      ornithorynqueMatB * matOfSL3Sign p b = matOfSL3Sign (sl3ActB p) (!b) := by decide

private lemma matA_pow_six : ornithorynqueMatA ^ 6 = 1 := by decide

private lemma matB_pow_six : ornithorynqueMatB ^ 6 = 1 := by decide

private lemma matOfSL3Sign_eq_one_iff :
    ∀ p : Fin 12 × Bool, ∀ b : Bool, matOfSL3Sign p b = 1 ↔ p = (0, false) ∧ b = false := by
  decide

private lemma matZ_mul_matOfSL3Sign_ne_one :
    ∀ p : Fin 12 × Bool, ∀ b : Bool,
      ornithorynqueMatZ * matOfSL3Sign p b ≠ 1 ∧
        (ornithorynqueMatZ * ornithorynqueMatZ) * matOfSL3Sign p b ≠ 1 := by decide

private noncomputable def permSignBool (f : ornithorynque.Aff) : Bool :=
  decide (Equiv.Perm.sign (ornithorynque.affVertexHom f) = -1)

private lemma permSignBool_eq_false_iff (f : ornithorynque.Aff) :
    permSignBool f = false ↔ Equiv.Perm.sign (ornithorynque.affVertexHom f) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign (ornithorynque.affVertexHom f)) with h | h <;>
    simp [permSignBool, h]

private lemma permSignBool_mul (f g : ornithorynque.Aff) :
    permSignBool (f * g) = xor (permSignBool f) (permSignBool g) := by
  simp only [permSignBool, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (ornithorynque.affVertexHom f)) with hf | hf <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign (ornithorynque.affVertexHom g)) with hg | hg <;>
    simp [hf, hg]

private lemma permSignBool_inv (f : ornithorynque.Aff) : permSignBool f⁻¹ = permSignBool f := by
  simp only [permSignBool, map_inv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (ornithorynque.affVertexHom f)) with h | h <;>
    simp [h]

private lemma actsByMat_inv_gen_mul {K : Type*} [Field K] {g y : ornithorynque.Aff}
    {M : Matrix (Fin 6) (Fin 6) ℤ} {act : Fin 12 × Bool → Fin 12 × Bool}
    (hg : ActsByMat K g M) (hpow6 : M ^ 6 = 1) (hsgn : permSignBool g = true)
    (hstep : ∀ p b, M * matOfSL3Sign p b = matOfSL3Sign (act p) (!b))
    (hact3 : ∀ p, act (act (act p)) = p)
    (hcode : sl3Code ((ornithorynque.affDerivative g)⁻¹ * ornithorynque.affDerivative y) =
      act (act (sl3Code (ornithorynque.affDerivative y))))
    (ihy : ActsByMat K y
      (matOfSL3Sign (sl3Code (ornithorynque.affDerivative y)) (permSignBool y))) :
    ActsByMat K (g⁻¹ * y)
      (matOfSL3Sign (sl3Code (ornithorynque.affDerivative (g⁻¹ * y)))
        (permSignBool (g⁻¹ * y))) := by
  have hinv := actsByMat_inv_of_mul_eq_one hg (by rw [← pow_succ, hpow6])
  have hmul : M ^ 5 * matOfSL3Sign (sl3Code (ornithorynque.affDerivative y)) (permSignBool y) =
      matOfSL3Sign (sl3Code (ornithorynque.affDerivative (g⁻¹ * y))) (permSignBool (g⁻¹ * y)) := by
    rw [map_mul, map_inv, hcode, permSignBool_mul, permSignBool_inv, hsgn, Bool.true_xor]
    simp only [pow_succ', Matrix.mul_assoc, hstep, pow_zero, Matrix.one_mul, Bool.not_not, hact3]
  rw [← hmul]; exact actsByMat_mul hinv ihy

private lemma actsByMat_of_mem_closure (K : Type*) [Field K] {w : ornithorynque.Aff}
    (hw : w ∈ Subgroup.closure ({ornithorynqueLiftA, ornithorynqueLiftB} : Set ornithorynque.Aff)) :
    ActsByMat K w (matOfSL3Sign (sl3Code (ornithorynque.affDerivative w)) (permSignBool w)) := by
  have hsA : permSignBool ornithorynqueLiftA = true := by
    simp [permSignBool, sign_affVertexHom_liftA]
  have hsB : permSignBool ornithorynqueLiftB = true := by
    simp [permSignBool, sign_affVertexHom_liftB]
  refine Subgroup.closure_induction_left (p := fun y _ ↦
    ActsByMat K y (matOfSL3Sign (sl3Code (ornithorynque.affDerivative y)) (permSignBool y)))
    ?_ ?_ ?_ hw
  · rw [(sl3Code_eq_zero_iff _).mpr (by rw [map_one]; exact Subgroup.one_mem _),
      (permSignBool_eq_false_iff 1).mpr (by simp),
      show matOfSL3Sign (0, false) false = 1 by decide]
    exact actsByMat_one K
  · rintro x (rfl | rfl) y _ ihy
    · rw [map_mul, sl3Code_mul_liftA, permSignBool_mul, hsA, Bool.true_xor, ← matA_mul_matOfSL3Sign]
      exact actsByMat_mul (affHomologyRep_liftA_basis K) ihy
    · rw [map_mul, sl3Code_mul_liftB, permSignBool_mul, hsB, Bool.true_xor, ← matB_mul_matOfSL3Sign]
      exact actsByMat_mul (affHomologyRep_liftB_basis K) ihy
  · rintro x (rfl | rfl) y _ ihy
    · exact actsByMat_inv_gen_mul (affHomologyRep_liftA_basis K) matA_pow_six hsA
        matA_mul_matOfSL3Sign sl3ActA_cube
        (sl3Code_mul_inv_of_cube sl3Code_mul_liftA sl3ActA_cube _) ihy
    · exact actsByMat_inv_gen_mul (affHomologyRep_liftB_basis K) matB_pow_six hsB
        matB_mul_matOfSL3Sign sl3ActB_cube
        (sl3Code_mul_inv_of_cube sl3Code_mul_liftB sl3ActB_cube _) ihy

/-- **Sharp characterization of trivial action on $H_1^{(0)}(M_4; K)$**: over any
characteristic-zero field $K$, $f \in \mathrm{Aff}(M_4)$ acts trivially on $H_1^{(0)}(M_4; K)$
iff $D_{M_4}(f) \in \Gamma(3)$, $f$ fixes $A_3$, and $\mathrm{sgn}(\Psi_{M_4}(f)) = 1$. -/
theorem ornithorynque_acts_trivially_zeroHolonomy_iff (K : Type*) [Field K] [CharZero K]
    (f : ornithorynque.Aff) :
    (∀ β ∈ ornithorynque.zeroHolonomySubmodule K, ornithorynque.affHomologyRep K f β = β) ↔
      ornithorynque.affDerivative f ∈ CongruenceSubgroup.Gamma 3 ∧
        ornithorynque.affVertexHom f ornithorynqueA3 = ornithorynqueA3 ∧
        Equiv.Perm.sign (ornithorynque.affVertexHom f) = 1 := by
  obtain ⟨u, w, hw, rfl⟩ := exists_autToAff_mul_mem_closure_ornithorynque f
  have hact_w := actsByMat_of_mem_closure K hw
  have hw3 := (fix_A123_of_mem_closure hw).2.2
  rcases eq_one_or_autGen_or_sq u with rfl | rfl | rfl
  · rw [map_one, one_mul, actsByMat_trivial_iff hact_w, matOfSL3Sign_eq_one_iff,
      sl3Code_eq_zero_iff, permSignBool_eq_false_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hw3, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  · rw [actsByMat_trivial_iff (actsByMat_mul (affHomologyRep_autGen_basis K) hact_w)]
    refine ⟨fun h ↦ absurd h (matZ_mul_matOfSL3Sign_ne_one _ _).1, fun ⟨_, hfix, _⟩ ↦ ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, hw3, affVertexHom_autGen_A3] at hfix
    exact absurd (congrArg ornithorynqueVerticesEquiv hfix) (by decide)
  · have hsq : ActsByMat K (ornithorynque.autToAff (ornithorynqueAutGen ^ 2))
        (ornithorynqueMatZ * ornithorynqueMatZ) := by
      rw [sq, map_mul]
      exact actsByMat_mul (affHomologyRep_autGen_basis K) (affHomologyRep_autGen_basis K)
    rw [actsByMat_trivial_iff (actsByMat_mul hsq hact_w)]
    refine ⟨fun h ↦ absurd h (matZ_mul_matOfSL3Sign_ne_one _ _).2, fun ⟨_, hfix, _⟩ ↦ ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, hw3, map_pow, map_pow, sq, Equiv.Perm.mul_apply,
      affVertexHom_autGen_A3, affVertexHom_autGen_A2] at hfix
    exact absurd (congrArg ornithorynqueVerticesEquiv hfix) (by decide)

/-- Equivalent form of `ornithorynque_acts_trivially_zeroHolonomy_iff` phrased via fixing all
three unramified vertices $A_1, A_2, A_3$. -/
theorem ornithorynque_acts_trivially_zeroHolonomy_iff_fix_A123 (K : Type*) [Field K] [CharZero K]
    (f : ornithorynque.Aff) :
    (∀ β ∈ ornithorynque.zeroHolonomySubmodule K, ornithorynque.affHomologyRep K f β = β) ↔
      ornithorynque.affDerivative f ∈ CongruenceSubgroup.Gamma 3 ∧
        (∀ P ∈ ({ornithorynqueA1, ornithorynqueA2, ornithorynqueA3} : Set ornithorynque.Vertices),
          ornithorynque.affVertexHom f P = P) ∧
        Equiv.Perm.sign (ornithorynque.affVertexHom f) = 1 := by
  rw [ornithorynque_acts_trivially_zeroHolonomy_iff K f]
  refine ⟨fun ⟨hG, hA3, hsgn⟩ ↦ ?_, fun ⟨hG, hall, hsgn⟩ ↦ ⟨hG, hall _ (by simp), hsgn⟩⟩
  obtain ⟨_, hA1, hA2⟩ := ornithorynque_fix_A1_A2_of_fix_A3 hA3
  exact ⟨hG, by rintro P (rfl | rfl | rfl); exacts [hA1, hA2, hA3], hsgn⟩

/-- Sufficiency: any $f \in \mathrm{Aff}(M_4)$ with $D_{M_4}(f) \in \Gamma(3)$ fixing every
vertex of $M_4$ acts trivially on $H_1^{(0)}(M_4; K)$ over any characteristic-zero field $K$. -/
theorem ornithorynque_acts_trivially_of_mem_Gamma3_of_fix_all (K : Type*) [Field K] [CharZero K]
    {f : ornithorynque.Aff}
    (hG : ornithorynque.affDerivative f ∈ CongruenceSubgroup.Gamma 3)
    (hfix : ∀ v : ornithorynque.Vertices, ornithorynque.affVertexHom f v = v) :
    ∀ β ∈ ornithorynque.zeroHolonomySubmodule K, ornithorynque.affHomologyRep K f β = β :=
  (ornithorynque_acts_trivially_zeroHolonomy_iff K f).mpr
    ⟨hG, hfix ornithorynqueA3, by rw [show ornithorynque.affVertexHom f = 1 from Equiv.ext hfix,
      map_one]⟩

/-- **Singularity-permuting trivial-action witness**:
$f = \widetilde{A}^3 \widetilde{B}^3 \in \mathrm{Aff}(M_4)$ lies over $\Gamma(3)$, fixes
$A_1, A_2, A_3$, and acts trivially on $H_1^{(0)}(M_4; K)$ over every characteristic-zero field
$K$, yet moves $\mathbf{X}_1 \mapsto \mathbf{Y}_1 \neq \mathbf{X}_1$. -/
theorem ornithorynque_exists_trivial_action_not_fixing_singularities (K : Type*) [Field K]
    [CharZero K] :
    ∃ f : ornithorynque.Aff,
      ornithorynque.affDerivative f ∈ CongruenceSubgroup.Gamma 3 ∧
        (∀ β ∈ ornithorynque.zeroHolonomySubmodule K, ornithorynque.affHomologyRep K f β = β) ∧
        ornithorynque.affVertexHom f ornithorynqueA1 = ornithorynqueA1 ∧
        ornithorynque.affVertexHom f ornithorynqueA2 = ornithorynqueA2 ∧
        ornithorynque.affVertexHom f ornithorynqueA3 = ornithorynqueA3 ∧
        ornithorynque.affVertexHom f ornithorynqueX1 ≠ ornithorynqueX1 := by
  let f : ornithorynque.Aff := ornithorynqueLiftA ^ 3 * ornithorynqueLiftB ^ 3
  have h0 : sl3Code 1 = (0, false) := (sl3Code_eq_zero_iff 1).mpr (Subgroup.one_mem _)
  have hfG : ornithorynque.affDerivative f ∈ CongruenceSubgroup.Gamma 3 := by
    rw [map_mul]; refine Subgroup.mul_mem _ ?_ ?_
    · rw [← sl3Code_eq_zero_iff, map_pow, ← mul_one (_ ^ 3), pow_succ', pow_succ', pow_one,
        mul_assoc, mul_assoc, sl3Code_mul_liftA, sl3Code_mul_liftA, sl3Code_mul_liftA,
        sl3ActA_cube, h0]
    · rw [← sl3Code_eq_zero_iff, map_pow, ← mul_one (_ ^ 3), pow_succ', pow_succ', pow_one,
        mul_assoc, mul_assoc, sl3Code_mul_liftB, sl3Code_mul_liftB, sl3Code_mul_liftB,
        sl3ActB_cube, h0]
  have hf_mem : f ∈ Subgroup.closure
      ({ornithorynqueLiftA, ornithorynqueLiftB} : Set ornithorynque.Aff) :=
    Subgroup.mul_mem _
      (Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) 3)
      (Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) 3)
  obtain ⟨hfA1, hfA2, hfA3⟩ := fix_A123_of_mem_closure hf_mem
  have hfX1 : ornithorynque.affVertexHom f ornithorynqueX1 = ornithorynqueY1 := by
    simp [f, pow_succ', Equiv.Perm.mul_apply]
  refine ⟨f, hfG, (ornithorynque_acts_trivially_zeroHolonomy_iff K f).mpr ⟨hfG, hfA3, by simp [f]⟩,
    hfA1, hfA2, hfA3, fun h ↦ absurd (congrArg ornithorynqueVerticesEquiv (hfX1 ▸ h)) (by decide)⟩

/-! ### 5. Kontsevich–Zorich Isotropic Subspaces and Subdivision Corollaries for $M_4$ -/

/-- Any finite origami covering $p : O_X \to M_4$ whose affine group descends into the
trivial-action subgroup of $\mathrm{Aff}(M_4)$ admits a nonzero $3$-dimensional
$\mathrm{Aff}(O_X)$-invariant $\omega_{O_X}$-isotropic subspace inside $p^*(H_1^{(0)}(M_4; K))$
over any characteristic-zero field $K$. -/
theorem exists_affInvariant_isotropic_subspace_of_ornithorynque {Sq_X : Type*} [Finite Sq_X]
    [Nonempty Sq_X] {O_X : Origami Sq_X} {p : Sq_X → Fin 12}
    (hp : IsCovering O_X ornithorynque p) (K : Type*) [Field K] [CharZero K]
    (hdesc : ∀ f_X : O_X.Aff, ∃ f_M : ornithorynque.Aff,
      AffDescendsAlong O_X ornithorynque p f_X f_M ∧
        ornithorynque.affDerivative f_M ∈ CongruenceSubgroup.Gamma 3 ∧
        ornithorynque.affVertexHom f_M ornithorynqueA3 = ornithorynqueA3 ∧
        Equiv.Perm.sign (ornithorynque.affVertexHom f_M) = 1) :
    ∃ E : Submodule K (O_X.Homology1 K),
      E ≠ ⊥ ∧ E ≤ hp.liftedZeroHolonomySubmodule K ∧ Module.finrank K E = 3 ∧
        (∀ f : O_X.Aff, E.map (O_X.affHomologyRep K f).toLinearMap = E) ∧
        (∀ x ∈ E, ∀ y ∈ E, O_X.intersectionForm K x y = 0) := by
  let Γ : Subgroup ornithorynque.Aff :=
    ((CongruenceSubgroup.Gamma 3).comap ornithorynque.affDerivative ⊓
      (MulAction.stabilizer (Equiv.Perm ornithorynque.Vertices) ornithorynqueA3).comap
        ornithorynque.affVertexHom) ⊓
      (Equiv.Perm.sign.comp ornithorynque.affVertexHom).ker
  obtain ⟨E, hne, hle, hdim, hinv, hiso, -⟩ :=
    hp.exists_affInvariant_isotropic_subspace isConnected_ornithorynque K Γ
      (fun f_X ↦ let ⟨f_M, hd, hG, hA, hs⟩ := hdesc f_X; ⟨f_M, ⟨⟨hG, hA⟩, hs⟩, hd⟩)
      (fun f_M ⟨⟨hG, hA⟩, hs⟩ ↦
        Or.inl ((ornithorynque_acts_trivially_zeroHolonomy_iff K f_M).mpr ⟨hG, hA, hs⟩))
      (r := 3) (by decide) (by rw [genus_ornithorynque])
  exact ⟨E, hne, hle, hdim, hinv, hiso⟩

/-- For every positive integer $m$ (`[NeZero m]`) and characteristic-zero field $K$, the
$m \times m$ subdivision of `ornithorynque` has $6$-dimensional zero-holonomy submodule. -/
theorem finrank_zeroHolonomySubmodule_ornithorynque_subdivide (m : ℕ) [NeZero m]
    (K : Type*) [Field K] [CharZero K] :
    Module.finrank K ((ornithorynque.subdivide m).zeroHolonomySubmodule K) = 6 := by
  rw [← (ornithorynque.subdivideZeroHolonomyEquiv isConnected_ornithorynque m K).finrank_eq,
    ornithorynque.finrank_zeroHolonomySubmodule K isConnected_ornithorynque, genus_ornithorynque]

end ZeroHolonomyAction

end Origami

end Dynamics
