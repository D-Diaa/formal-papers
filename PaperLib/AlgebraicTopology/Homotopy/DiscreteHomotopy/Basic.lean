module

public import PaperLib.AlgebraicTopology.Singular.DiscreteCubicalHomology.Basic
public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Based Grid Maps, Grid Homotopies, Discrete Homotopy, and Unit Cubes

This module develops foundational infrastructure for discrete homotopy theory of simple graphs
following the cubical grid-map approach (Barcelo–Capraro–White and Carranza–Kapulkin):

1. **Based grid maps (`PaperLib.SimpleGraph.BasedGridMap`)**: non-expansive graph maps
   `intLatticeGraph d → G` stabilizing at a basepoint `v₀` outside a bounded $\ell_\infty$ box,
   with `DFunLike`, pointwise extensionality, and constant based grid maps `BasedGridMap.const`.
2. **Grid homotopies and discrete homotopy sets (`PaperLib.SimpleGraph.GridHomotopy`,
   `PaperLib.SimpleGraph.DiscreteHomotopic`, `PaperLib.SimpleGraph.DiscreteHomotopy`)**: length-`m`
   grid homotopies on the box product `(intLatticeGraph d) □ pathGraph (m + 1)`, reflexivity, time
   reversal (`Fin.rev`), concatenation (`GridHomotopy.trans`), the resulting equivalence relation
   and setoid `discreteHomotopySetoid`, and the pointed quotient `DiscreteHomotopy G d v₀`.
3. **Unit grid cubes, slices, and homotopy prisms (`PaperLib.SimpleGraph.unitCubeEmbed`,
   `PaperLib.SimpleGraph.BasedGridMap.unitCube`, `PaperLib.SimpleGraph.GridHomotopy.slice`,
   `PaperLib.SimpleGraph.GridHomotopy.sliceCube`, `PaperLib.SimpleGraph.GridHomotopy.cube`)**:
   canonical embeddings `hypercubeGraph d ↪g intLatticeGraph d`, induced singular cubes on based
   grid maps and time slices, $(d + 1)$-dimensional homotopy prism cubes, and exact cubical face
   identities along both the temporal direction `Fin.last d` and spatial directions `i.castSucc`.
4. **Box stabilization and finiteness (`PaperLib.SimpleGraph.cubeBox`)**: finite $\ell_\infty$-type
   cube boxes `cubeBox d N`, support containment inside `cubeBox d N` for nontrivial support sets,
   finiteness of non-trivially supported unit cubes, and vanishing of outer spatial boundary faces
   of homotopy prisms.
5. **Concrete examples (under standard Lean axioms)**: nontriviality of $\pi_0$ on the edgeless
   two-vertex graph `⊥ : SimpleGraph (Fin 2)` and a concrete $4$-step based loop around the square
   `hypercubeGraph 2`.

## Main declarations

- `PaperLib.SimpleGraph.BasedGridMap`, `PaperLib.SimpleGraph.basedGridMap_def`,
  `PaperLib.SimpleGraph.BasedGridMap.const`, `PaperLib.SimpleGraph.BasedGridMap.const_apply`.
- `PaperLib.SimpleGraph.GridHomotopy`, `PaperLib.SimpleGraph.gridHomotopy_def`,
  `PaperLib.SimpleGraph.GridHomotopy.refl`, `PaperLib.SimpleGraph.GridHomotopy.symm`,
  `PaperLib.SimpleGraph.GridHomotopy.trans`, `PaperLib.SimpleGraph.GridHomotopy.eq_of_bot`.
- `PaperLib.SimpleGraph.DiscreteHomotopic`, `PaperLib.SimpleGraph.discreteHomotopic_equivalence`,
  `PaperLib.SimpleGraph.discreteHomotopySetoid`, `PaperLib.SimpleGraph.DiscreteHomotopy`,
  `PaperLib.SimpleGraph.discreteHomotopy_zero_def`,
  `PaperLib.SimpleGraph.discreteHomotopy_mk_eq_zero_iff`.
- `PaperLib.SimpleGraph.unitCubeEmbed`, `PaperLib.SimpleGraph.unitCubeEmbed_def`,
  `PaperLib.SimpleGraph.unitCubeEmbed_apply`, `PaperLib.SimpleGraph.BasedGridMap.unitCube`,
  `PaperLib.SimpleGraph.BasedGridMap.unitCube_apply`, `PaperLib.SimpleGraph.GridHomotopy.slice`,
  `PaperLib.SimpleGraph.GridHomotopy.slice_zero`, `PaperLib.SimpleGraph.GridHomotopy.slice_last`,
  `PaperLib.SimpleGraph.GridHomotopy.slice_apply`, `PaperLib.SimpleGraph.GridHomotopy.sliceCube`,
  `PaperLib.SimpleGraph.GridHomotopy.cube`, `PaperLib.SimpleGraph.GridHomotopy.cube_apply`,
  `PaperLib.SimpleGraph.GridHomotopy.cube_face_last_false`,
  `PaperLib.SimpleGraph.GridHomotopy.cube_face_last_true`,
  `PaperLib.SimpleGraph.GridHomotopy.cube_face_castSucc_true`.
- `PaperLib.SimpleGraph.cubeBox`, `PaperLib.SimpleGraph.mem_cubeBox_iff`,
  `PaperLib.SimpleGraph.unitCube_eq_const_of_notMem_cubeBox`,
  `PaperLib.SimpleGraph.unitCube_supportedBy_subset_cubeBox`,
  `PaperLib.SimpleGraph.finite_unitCube_supportedBy`,
  `PaperLib.SimpleGraph.GridHomotopy.cube_face_not_supportedBy_of_boundary`.

## References

* E. Babson, H. Barcelo, M. de Longueville, and R. Laubenbacher, *Homotopy theory of graphs*,
  J. Algebraic Combin. **24** (2006), no. 1, 31–44, `doi:10.1007/s10801-006-9100-0`.
* H. Barcelo, V. Capraro, and J. A. White, *Discrete homology theory for metric spaces*,
  Bull. Lond. Math. Soc. **46** (2014), no. 5, 889–905, `doi:10.1112/blms/bdu043`.
* H. Barcelo, X. Kramer, R. Laubenbacher, and C. Weaver, *Foundations of a Connectivity Theory
  for Simplicial Complexes*, Adv. in Appl. Math. **26** (2001), no. 2, 97–128,
  `doi:10.1006/aama.2000.0710`.
* D. Carranza and K. Kapulkin, *Cubical setting for discrete homotopy theory, revisited*,
  J. Lond. Math. Soc. (2) **110** (2024), no. 2, e12977, `doi:10.1112/jlms.12977`.
-/

public section

open _root_.SimpleGraph (hypercubeGraph hypercubeGraph_adj intLatticeGraph intLatticeGraph_adj
  intLatticeGraph_adj_iff_exists_unique_coord pathGraph pathGraph_adj boxProd boxProd_adj
  boxProd_adj_left boxProd_adj_right boxProdLeft)
open _root_.Combinatorics.Grid (intLInfNorm intLInfNorm_def natAbs_le_intLInfNorm
  intAxisPoint intAxisPoint_apply)

namespace PaperLib

namespace SimpleGraph

/-! ### Based grid maps -/

/-- A based `d`-dimensional grid map into a simple graph `G` with basepoint `v₀`: a non-expansive
graph map `intLatticeGraph d → G` that equals `v₀` outside a bounded $\ell_\infty$ box. -/
@[ext]
structure BasedGridMap {V : Type*} (G : _root_.SimpleGraph V) (d : ℕ) (v₀ : V) where
  /-- The underlying graph map from the `d`-dimensional integer lattice graph to `G`. -/
  toGraphMap : GraphMap (intLatticeGraph d) G
  /-- Uniform stabilization at `v₀` outside a bounded $\ell_\infty$ radius. -/
  stabilizes : ∃ N : ℕ, ∀ x : Fin d → ℤ, N ≤ intLInfNorm x → toGraphMap x = v₀

namespace BasedGridMap

section Basic

variable {V : Type*} {G : _root_.SimpleGraph V} {d : ℕ} {v₀ : V}

/-- `DFunLike` instance coercing a `BasedGridMap G d v₀` to a vertex function
`(Fin d → ℤ) → V`. -/
instance instDFunLikeBasedGridMap :
    DFunLike (BasedGridMap G d v₀) (Fin d → ℤ) (fun _ ↦ V) where
  coe α := α.toGraphMap
  coe_injective α β h := by cases α; cases β; congr 1; exact DFunLike.coe_injective h

@[simp, grind =]
theorem coe_mk (f : GraphMap (intLatticeGraph d) G)
    (hf : ∃ N : ℕ, ∀ x : Fin d → ℤ, N ≤ intLInfNorm x → f x = v₀) :
    ((⟨f, hf⟩ : BasedGridMap G d v₀) : (Fin d → ℤ) → V) = f := rfl

@[simp]
theorem toGraphMap_apply (α : BasedGridMap G d v₀) (x : Fin d → ℤ) :
    α.toGraphMap x = α x := rfl

/-- Pointwise extensionality for `PaperLib.SimpleGraph.BasedGridMap`. -/
theorem ext_apply {α β : BasedGridMap G d v₀} (h : ∀ x : Fin d → ℤ, α x = β x) : α = β :=
  DFunLike.ext α β h

/-- A based grid map sends adjacent lattice points either to adjacent vertices or to the same
vertex. -/
theorem map_adj_or_eq (α : BasedGridMap G d v₀) {x y : Fin d → ℤ}
    (h : (intLatticeGraph d).Adj x y) : G.Adj (α x) (α y) ∨ α x = α y :=
  α.toGraphMap.map_adj_or_eq h

/-- A based grid map preserves the reflexive closure of lattice adjacency. -/
theorem map_refl_adj (α : BasedGridMap G d v₀) {x y : Fin d → ℤ}
    (h : (intLatticeGraph d).Adj x y ∨ x = y) : G.Adj (α x) (α y) ∨ α x = α y :=
  α.toGraphMap.map_refl_adj h

/-- The constant based grid map sending every lattice point in $\mathbb{Z}^d$ to `v₀`. -/
@[expose] def const (G : _root_.SimpleGraph V) (d : ℕ) (v₀ : V) : BasedGridMap G d v₀ :=
  ⟨GraphMap.const (intLatticeGraph d) G v₀,
    ⟨0, fun x _ ↦ GraphMap.const_apply (intLatticeGraph d) G v₀ x⟩⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.BasedGridMap.const`. -/
theorem const_def (G : _root_.SimpleGraph V) (d : ℕ) (v₀ : V) :
    const G d v₀ = ⟨GraphMap.const (intLatticeGraph d) G v₀,
      ⟨0, fun x _ ↦ GraphMap.const_apply (intLatticeGraph d) G v₀ x⟩⟩ := rfl

@[simp, grind =]
theorem const_apply (G : _root_.SimpleGraph V) (d : ℕ) (v₀ : V) (x : Fin d → ℤ) :
    const G d v₀ x = v₀ := rfl

@[simp]
theorem toGraphMap_const (G : _root_.SimpleGraph V) (d : ℕ) (v₀ : V) :
    (const G d v₀).toGraphMap = GraphMap.const (intLatticeGraph d) G v₀ := rfl

end Basic

end BasedGridMap

/-- Definitional evaluation of a `BasedGridMap` constructed via `⟨f, hf⟩`. -/
theorem basedGridMap_def {V : Type*} {G : _root_.SimpleGraph V} {d : ℕ} {v₀ : V}
    (f : GraphMap (intLatticeGraph d) G)
    (hf : ∃ N : ℕ, ∀ x : Fin d → ℤ, N ≤ intLInfNorm x → f x = v₀) :
    ∀ x : Fin d → ℤ, (⟨f, hf⟩ : BasedGridMap G d v₀) x = f x :=
  fun _ ↦ rfl

/-! ### Discrete grid homotopies -/

/-- A discrete grid homotopy of length `m` between based grid maps `α` and `β`: a non-expansive
graph map `(intLatticeGraph d) □ pathGraph (m + 1) → G` restricting to `α` at `t = 0`, to `β` at
`t = Fin.last m`, and stabilizing at `v₀` outside a bounded $\ell_\infty$ spatial box uniformly
in time `t`. -/
@[ext]
structure GridHomotopy {V : Type*} {G : _root_.SimpleGraph V} {d : ℕ} {v₀ : V}
    (α β : BasedGridMap G d v₀) (m : ℕ) where
  /-- The underlying graph map on the lattice-path box product. -/
  toGraphMap : GraphMap ((intLatticeGraph d) □ pathGraph (m + 1)) G
  /-- Boundary condition at initial time `0`. -/
  map_zero : ∀ x : Fin d → ℤ, toGraphMap (x, 0) = α x
  /-- Boundary condition at terminal time `Fin.last m`. -/
  map_last : ∀ x : Fin d → ℤ, toGraphMap (x, Fin.last m) = β x
  /-- Uniform spatial stabilization at `v₀` outside a bounded $\ell_\infty$ spatial box uniformly
  in time `t`. -/
  stabilizes : ∃ N : ℕ, ∀ (x : Fin d → ℤ) (t : Fin (m + 1)),
    N ≤ intLInfNorm x → toGraphMap (x, t) = v₀

namespace GridHomotopy

section Basic

variable {V : Type*} {G : _root_.SimpleGraph V} {d : ℕ} {v₀ : V} {α β γ : BasedGridMap G d v₀}
  {m : ℕ}

/-- `DFunLike` instance coercing a `GridHomotopy α β m` to a function
`(Fin d → ℤ) × Fin (m + 1) → V`. -/
instance instDFunLikeGridHomotopy :
    DFunLike (GridHomotopy α β m) ((Fin d → ℤ) × Fin (m + 1)) (fun _ ↦ V) where
  coe h := h.toGraphMap
  coe_injective h₁ h₂ eq := by cases h₁; cases h₂; congr 1; exact DFunLike.coe_injective eq

@[simp, grind =]
theorem coe_mk (f : GraphMap ((intLatticeGraph d) □ pathGraph (m + 1)) G)
    (h0 : ∀ x : Fin d → ℤ, f (x, 0) = α x)
    (hlast : ∀ x : Fin d → ℤ, f (x, Fin.last m) = β x)
    (hstab : ∃ N : ℕ, ∀ (x : Fin d → ℤ) (t : Fin (m + 1)), N ≤ intLInfNorm x → f (x, t) = v₀) :
    ((⟨f, h0, hlast, hstab⟩ : GridHomotopy α β m) :
      (Fin d → ℤ) × Fin (m + 1) → V) = f := rfl

@[simp]
theorem toGraphMap_apply (h : GridHomotopy α β m) (p : (Fin d → ℤ) × Fin (m + 1)) :
    h.toGraphMap p = h p := rfl

/-- Pointwise extensionality for `PaperLib.SimpleGraph.GridHomotopy`. -/
theorem ext_apply {h₁ h₂ : GridHomotopy α β m}
    (h : ∀ p : (Fin d → ℤ) × Fin (m + 1), h₁ p = h₂ p) : h₁ = h₂ :=
  DFunLike.ext h₁ h₂ h

/-- Initial boundary evaluation of a grid homotopy at `t = 0`. -/
@[simp, grind =]
theorem apply_zero (h : GridHomotopy α β m) (x : Fin d → ℤ) : h (x, 0) = α x :=
  h.map_zero x

/-- Terminal boundary evaluation of a grid homotopy at `t = Fin.last m`. -/
@[simp, grind =]
theorem apply_last (h : GridHomotopy α β m) (x : Fin d → ℤ) : h (x, Fin.last m) = β x :=
  h.map_last x

/-- A grid homotopy sends box-product adjacent pairs either to adjacent vertices or to equal
vertices. -/
theorem map_adj_or_eq (h : GridHomotopy α β m) {u v : (Fin d → ℤ) × Fin (m + 1)}
    (hadj : ((intLatticeGraph d) □ pathGraph (m + 1)).Adj u v) :
    G.Adj (h u) (h v) ∨ h u = h v :=
  h.toGraphMap.map_adj_or_eq hadj

/-- The constant length-`0` reflexivity grid homotopy from `α` to `α`. -/
@[expose] def refl (α : BasedGridMap G d v₀) : GridHomotopy α α 0 where
  toGraphMap :=
    ⟨fun p ↦ α p.1, by
      rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ hadj
      rw [boxProd_adj] at hadj
      rcases hadj with ⟨hx, _⟩ | ⟨_, hx⟩
      · exact α.map_adj_or_eq hx
      · exact Or.inr (congrArg α hx)⟩
  map_zero _ := rfl
  map_last _ := rfl
  stabilizes := by
    obtain ⟨N, hN⟩ := α.stabilizes
    exact ⟨N, fun x _ hx ↦ hN x hx⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.GridHomotopy.refl`. -/
theorem refl_def (α : BasedGridMap G d v₀) :
    (refl α : (Fin d → ℤ) × Fin 1 → V) = fun p ↦ α p.1 := rfl

@[simp, grind =]
theorem refl_apply (α : BasedGridMap G d v₀) (p : (Fin d → ℤ) × Fin 1) :
    refl α p = α p.1 := rfl

private lemma pathGraph_adj_rev {n : ℕ} {a b : Fin (n + 1)}
    (hab : (pathGraph (n + 1)).Adj a b) :
    (pathGraph (n + 1)).Adj a.rev b.rev := by
  rw [pathGraph_adj] at hab ⊢
  simp only [Fin.val_rev]
  omega

/-- Time-reversal symmetry of a grid homotopy using `Fin.rev`. -/
@[expose] def symm (h : GridHomotopy α β m) : GridHomotopy β α m where
  toGraphMap :=
    ⟨fun p ↦ h (p.1, p.2.rev), by
      rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ hadj
      rw [boxProd_adj] at hadj
      refine h.map_adj_or_eq ?_
      rw [boxProd_adj]
      rcases hadj with ⟨hx, rfl⟩ | ⟨ht, rfl⟩
      · exact Or.inl ⟨hx, rfl⟩
      · exact Or.inr ⟨pathGraph_adj_rev ht, rfl⟩⟩
  map_zero x := by simp [Fin.rev_zero]
  map_last x := by simp [Fin.rev_last]
  stabilizes := by
    obtain ⟨N, hN⟩ := h.stabilizes
    exact ⟨N, fun x t hx ↦ hN x t.rev hx⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.GridHomotopy.symm`. -/
theorem symm_def (h : GridHomotopy α β m) :
    (h.symm : (Fin d → ℤ) × Fin (m + 1) → V) = fun p ↦ h (p.1, p.2.rev) := rfl

@[simp, grind =]
theorem symm_apply (h : GridHomotopy α β m) (p : (Fin d → ℤ) × Fin (m + 1)) :
    h.symm p = h (p.1, p.2.rev) := rfl

@[simp]
theorem symm_symm (h : GridHomotopy α β m) : h.symm.symm = h :=
  ext_apply fun ⟨x, t⟩ ↦ by simp

section Trans

private lemma trans_eval_ge {m₁ m₂ : ℕ}
    (h₁ : GridHomotopy α β m₁) (h₂ : GridHomotopy β γ m₂)
    (x : Fin d → ℤ) {t : Fin (m₁ + m₂ + 1)} (ht : m₁ ≤ t.val) :
    (if hle : t.val ≤ m₁ then h₁ (x, ⟨t.val, Nat.lt_succ_of_le hle⟩)
      else h₂ (x, ⟨t.val - m₁, by omega⟩)) =
      h₂ (x, ⟨t.val - m₁, by omega⟩) := by
  by_cases hle : t.val ≤ m₁
  · have htm : t.val = m₁ := by omega
    simp only [hle, ↓reduceDIte]
    have h1 : (⟨t.val, Nat.lt_succ_of_le hle⟩ : Fin (m₁ + 1)) = Fin.last m₁ := Fin.ext htm
    have h2 : (⟨t.val - m₁, by omega⟩ : Fin (m₂ + 1)) = 0 := Fin.ext (by simp [htm])
    rw [h1, h2, h₁.apply_last, h₂.apply_zero]
  · simp only [hle, ↓reduceDIte]

private lemma trans_step_aux {m₁ m₂ : ℕ}
    (h₁ : GridHomotopy α β m₁) (h₂ : GridHomotopy β γ m₂)
    (x : Fin d → ℤ) {t₁ t₂ : Fin (m₁ + m₂ + 1)} (hstep : t₁.val + 1 = t₂.val) :
    G.Adj
      (if hle : t₁.val ≤ m₁ then h₁ (x, ⟨t₁.val, Nat.lt_succ_of_le hle⟩)
        else h₂ (x, ⟨t₁.val - m₁, by omega⟩))
      (if hle : t₂.val ≤ m₁ then h₁ (x, ⟨t₂.val, Nat.lt_succ_of_le hle⟩)
        else h₂ (x, ⟨t₂.val - m₁, by omega⟩)) ∨
      (if hle : t₁.val ≤ m₁ then h₁ (x, ⟨t₁.val, Nat.lt_succ_of_le hle⟩)
        else h₂ (x, ⟨t₁.val - m₁, by omega⟩)) =
      (if hle : t₂.val ≤ m₁ then h₁ (x, ⟨t₂.val, Nat.lt_succ_of_le hle⟩)
        else h₂ (x, ⟨t₂.val - m₁, by omega⟩)) := by
  by_cases ht₂ : t₂.val ≤ m₁
  · have ht₁ : t₁.val ≤ m₁ := by omega
    simp only [ht₁, ht₂, ↓reduceDIte]
    refine h₁.map_adj_or_eq ?_
    rw [boxProd_adj_right, pathGraph_adj]
    exact Or.inl hstep
  · have ht₁ : m₁ ≤ t₁.val := by omega
    have ht₂' : m₁ ≤ t₂.val := by omega
    rw [trans_eval_ge h₁ h₂ x ht₁, trans_eval_ge h₁ h₂ x ht₂']
    refine h₂.map_adj_or_eq ?_
    rw [boxProd_adj_right, pathGraph_adj]
    exact Or.inl (by simp; omega)

/-- Concatenation of grid homotopies `h₁ : GridHomotopy α β m₁` and `h₂ : GridHomotopy β γ m₂`
along the seam `h₁ (x, Fin.last m₁) = β x = h₂ (x, 0)`. -/
@[expose] def trans {m₁ m₂ : ℕ} (h₁ : GridHomotopy α β m₁) (h₂ : GridHomotopy β γ m₂) :
    GridHomotopy α γ (m₁ + m₂) where
  toGraphMap :=
    ⟨fun p ↦ if ht : p.2.val ≤ m₁ then h₁ (p.1, ⟨p.2.val, Nat.lt_succ_of_le ht⟩)
      else h₂ (p.1, ⟨p.2.val - m₁, by omega⟩),
      by
        rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ hadj
        rw [boxProd_adj] at hadj
        rcases hadj with ⟨hx, rfl⟩ | ⟨ht, rfl⟩
        · by_cases ht₁ : t₁.val ≤ m₁
          · simp only [ht₁, ↓reduceDIte]
            refine h₁.map_adj_or_eq ?_
            rw [boxProd_adj_left]
            exact hx
          · have ht₁' : m₁ ≤ t₁.val := by omega
            simp only [trans_eval_ge h₁ h₂ _ ht₁']
            refine h₂.map_adj_or_eq ?_
            rw [boxProd_adj_left]
            exact hx
        · rw [pathGraph_adj] at ht
          rcases ht with hstep | hstep
          · exact trans_step_aux h₁ h₂ x₁ hstep
          · exact (trans_step_aux h₁ h₂ x₁ hstep).elim
              (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)⟩
  map_zero x := by
    simp only [GraphMap.coe_mk, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact h₁.apply_zero x
  map_last x := by
    simp only [GraphMap.coe_mk]
    rw [trans_eval_ge h₁ h₂ x (by simp)]
    have hlast : (⟨(Fin.last (m₁ + m₂)).val - m₁, by omega⟩ : Fin (m₂ + 1)) =
        Fin.last m₂ := Fin.ext (by simp)
    rw [hlast]; exact h₂.apply_last x
  stabilizes := by
    obtain ⟨N₁, hN₁⟩ := h₁.stabilizes
    obtain ⟨N₂, hN₂⟩ := h₂.stabilizes
    refine ⟨max N₁ N₂, fun x t hx ↦ ?_⟩
    have hx₁ : N₁ ≤ intLInfNorm x := le_trans (le_max_left _ _) hx
    have hx₂ : N₂ ≤ intLInfNorm x := le_trans (le_max_right _ _) hx
    simp only [GraphMap.coe_mk]
    by_cases ht : t.val ≤ m₁
    · simp only [ht, ↓reduceDIte]; exact hN₁ x _ hx₁
    · rw [trans_eval_ge h₁ h₂ x (by omega)]; exact hN₂ x _ hx₂

/-- Evaluation of `GridHomotopy.trans` on the first phase `t.val ≤ m₁`. -/
theorem trans_apply_of_le {m₁ m₂ : ℕ} (h₁ : GridHomotopy α β m₁) (h₂ : GridHomotopy β γ m₂)
    (x : Fin d → ℤ) {t : Fin (m₁ + m₂ + 1)} (ht : t.val ≤ m₁) :
    h₁.trans h₂ (x, t) = h₁ (x, ⟨t.val, Nat.lt_succ_of_le ht⟩) := by
  simp only [trans, coe_mk, GraphMap.coe_mk, ht, ↓reduceDIte]

/-- Evaluation of `GridHomotopy.trans` on the second phase `m₁ ≤ t.val` (including the seam
`t.val = m₁`). -/
theorem trans_apply_of_ge {m₁ m₂ : ℕ} (h₁ : GridHomotopy α β m₁) (h₂ : GridHomotopy β γ m₂)
    (x : Fin d → ℤ) {t : Fin (m₁ + m₂ + 1)} (ht : m₁ ≤ t.val) :
    h₁.trans h₂ (x, t) = h₂ (x, ⟨t.val - m₁, by omega⟩) := by
  simp only [trans, coe_mk, GraphMap.coe_mk]
  exact trans_eval_ge h₁ h₂ x ht

end Trans

/-- Any grid homotopy valued in the edgeless graph `⊥` connects equal based grid maps. -/
theorem eq_of_bot {α β : BasedGridMap (⊥ : _root_.SimpleGraph V) d v₀}
    (h : GridHomotopy α β m) : α = β := by
  refine BasedGridMap.ext_apply fun x ↦ ?_
  have hstep : ∀ k : ℕ, (hk : k ≤ m) → h (x, ⟨k, Nat.lt_succ_of_le hk⟩) = h (x, 0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hadj : ((intLatticeGraph d) □ pathGraph (m + 1)).Adj
          (x, ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)
          (x, ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
        rw [boxProd_adj_right, pathGraph_adj]
        exact Or.inl rfl
      have heq : h (x, ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) =
          h (x, ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
        simpa using h.map_adj_or_eq hadj
      exact heq.symm.trans (ih (Nat.le_of_succ_le hk))
  have hlast := hstep m le_rfl
  rw [show (⟨m, Nat.lt_succ_of_le le_rfl⟩ : Fin (m + 1)) = Fin.last m from rfl,
    h.apply_last, h.apply_zero] at hlast
  exact hlast.symm

end Basic

end GridHomotopy

/-- Definitional evaluation of a `GridHomotopy` constructed via `⟨f, h0, hlast, hstab⟩`. -/
theorem gridHomotopy_def {V : Type*} {G : _root_.SimpleGraph V} {d : ℕ} {v₀ : V}
    {α β : BasedGridMap G d v₀} {m : ℕ}
    (f : GraphMap ((intLatticeGraph d) □ pathGraph (m + 1)) G)
    (h0 : ∀ x : Fin d → ℤ, f (x, 0) = α x)
    (hlast : ∀ x : Fin d → ℤ, f (x, Fin.last m) = β x)
    (hstab : ∃ N : ℕ, ∀ (x : Fin d → ℤ) (t : Fin (m + 1)), N ≤ intLInfNorm x → f (x, t) = v₀) :
    ∀ p : (Fin d → ℤ) × Fin (m + 1),
      (⟨f, h0, hlast, hstab⟩ : GridHomotopy α β m) p = f p :=
  fun _ ↦ rfl

/-! ### Discrete homotopy relation and pointed homotopy set -/

section DiscreteHomotopyQuotient

variable {V : Type*} {G : _root_.SimpleGraph V} {d : ℕ} {v₀ : V}

/-- Two based grid maps `α` and `β` are discretely homotopic if there exists `m : ℕ` and a
`GridHomotopy α β m`. -/
@[expose] def DiscreteHomotopic (α β : BasedGridMap G d v₀) : Prop :=
  ∃ m : ℕ, Nonempty (GridHomotopy α β m)

/-- Definitional expansion of `PaperLib.SimpleGraph.DiscreteHomotopic`. -/
theorem discreteHomotopic_def (α β : BasedGridMap G d v₀) :
    DiscreteHomotopic α β = (∃ m : ℕ, Nonempty (GridHomotopy α β m)) := rfl

@[grind =]
theorem discreteHomotopic_iff (α β : BasedGridMap G d v₀) :
    DiscreteHomotopic α β ↔ ∃ m : ℕ, Nonempty (GridHomotopy α β m) := Iff.rfl

/-- Reflexivity of `PaperLib.SimpleGraph.DiscreteHomotopic`. -/
theorem DiscreteHomotopic.refl (α : BasedGridMap G d v₀) : DiscreteHomotopic α α :=
  ⟨0, ⟨GridHomotopy.refl α⟩⟩

/-- Symmetry of `PaperLib.SimpleGraph.DiscreteHomotopic`. -/
theorem DiscreteHomotopic.symm {α β : BasedGridMap G d v₀} (h : DiscreteHomotopic α β) :
    DiscreteHomotopic β α := by
  obtain ⟨m, ⟨h'⟩⟩ := h
  exact ⟨m, ⟨h'.symm⟩⟩

/-- Transitivity of `PaperLib.SimpleGraph.DiscreteHomotopic`. -/
theorem DiscreteHomotopic.trans {α β γ : BasedGridMap G d v₀}
    (h₁ : DiscreteHomotopic α β) (h₂ : DiscreteHomotopic β γ) :
    DiscreteHomotopic α γ := by
  obtain ⟨m₁, ⟨h₁'⟩⟩ := h₁
  obtain ⟨m₂, ⟨h₂'⟩⟩ := h₂
  exact ⟨m₁ + m₂, ⟨h₁'.trans h₂'⟩⟩

/-- Discrete homotopy is an equivalence relation on `BasedGridMap G d v₀`. -/
theorem discreteHomotopic_equivalence (G : _root_.SimpleGraph V) (d : ℕ) (v₀ : V) :
    Equivalence (DiscreteHomotopic (G := G) (d := d) (v₀ := v₀)) where
  refl := DiscreteHomotopic.refl
  symm := DiscreteHomotopic.symm
  trans := DiscreteHomotopic.trans

/-- The canonical setoid on `BasedGridMap G d v₀` induced by `DiscreteHomotopic`. -/
@[expose] def discreteHomotopySetoid (G : _root_.SimpleGraph V) (d : ℕ) (v₀ : V) :
    Setoid (BasedGridMap G d v₀) where
  r := DiscreteHomotopic
  iseqv := discreteHomotopic_equivalence G d v₀

/-- Typeclass `Setoid` instance on `BasedGridMap G d v₀` enabling `⟦α⟧` quotient notation. -/
@[instance_reducible]
instance instSetoidBasedGridMap : Setoid (BasedGridMap G d v₀) :=
  discreteHomotopySetoid G d v₀

/-- The `d`-th discrete homotopy set $\pi_d^{\mathrm{disc}}(G, v_0)$ of a pointed simple graph
`(G, v₀)`: the quotient of `BasedGridMap G d v₀` by `DiscreteHomotopic`. -/
abbrev DiscreteHomotopy (G : _root_.SimpleGraph V) (d : ℕ) (v₀ : V) :=
  Quotient (discreteHomotopySetoid G d v₀)

/-- Distinguished basepoint `0` of `DiscreteHomotopy G d v₀`, represented by the constant based
grid map at `v₀`. -/
instance instZeroDiscreteHomotopy : Zero (DiscreteHomotopy G d v₀) :=
  ⟨Quotient.mk (discreteHomotopySetoid G d v₀) (BasedGridMap.const G d v₀)⟩

/-- Definitional expansion of `0 : DiscreteHomotopy G d v₀`. -/
theorem discreteHomotopy_zero_def (G : _root_.SimpleGraph V) (d : ℕ) (v₀ : V) :
    (0 : DiscreteHomotopy G d v₀) = ⟦BasedGridMap.const G d v₀⟧ := rfl

/-- Equality of homotopy classes in `DiscreteHomotopy G d v₀` is `DiscreteHomotopic`. -/
theorem discreteHomotopy_mk_eq_mk_iff {α β : BasedGridMap G d v₀} :
    (⟦α⟧ : DiscreteHomotopy G d v₀) = ⟦β⟧ ↔ DiscreteHomotopic α β :=
  Quotient.eq

/-- A class `⟦α⟧ : DiscreteHomotopy G d v₀` is trivial if and only if `α` admits a grid
homotopy to the constant based grid map at `v₀`. -/
@[grind =]
theorem discreteHomotopy_mk_eq_zero_iff (α : BasedGridMap G d v₀) :
    (⟦α⟧ : DiscreteHomotopy G d v₀) = 0 ↔
      ∃ m : ℕ, Nonempty (GridHomotopy α (BasedGridMap.const G d v₀) m) := by
  rw [discreteHomotopy_zero_def, discreteHomotopy_mk_eq_mk_iff, discreteHomotopic_iff]

end DiscreteHomotopyQuotient

/-! ### Unit cubes on grids and grid homotopies -/

section UnitCubes

variable {V : Type*} {G : _root_.SimpleGraph V} {d : ℕ} {v₀ : V}

/-- The canonical unit grid-cube embedding `hypercubeGraph d ↪g intLatticeGraph d` anchored at
`c : Fin d → ℤ`, sending `v : Fin d → Bool` to `fun i ↦ c i + if v i then 1 else 0`. -/
@[expose] def unitCubeEmbed {d : ℕ} (c : Fin d → ℤ) :
    hypercubeGraph d ↪g intLatticeGraph d where
  toFun v i := c i + if v i then 1 else 0
  inj' u v h := by
    ext i; have hi := congrFun h i; dsimp only at hi
    cases hu : u i <;> cases hv : v i <;> simp_all
  map_rel_iff' {u v} := by
    change (intLatticeGraph d).Adj (fun i ↦ c i + if u i then 1 else 0)
        (fun i ↦ c i + if v i then 1 else 0) ↔ (hypercubeGraph d).Adj u v
    rw [intLatticeGraph_adj_iff_exists_unique_coord, hypercubeGraph_adj]
    refine ⟨fun ⟨i, heq, _⟩ ↦ ⟨i, ?_, fun j hj ↦ ?_⟩,
      fun ⟨i, hne, heq⟩ ↦ ⟨i, fun j hj ↦ by simp [heq j hj], ?_⟩⟩
    · cases hu : u i <;> cases hv : v i <;> simp_all
    · have hj' := heq j hj; cases hu : u j <;> cases hv : v j <;> simp_all
    · cases hu : u i <;> cases hv : v i <;> simp_all

/-- Definitional expansion of `PaperLib.SimpleGraph.unitCubeEmbed`. -/
theorem unitCubeEmbed_def {d : ℕ} (c : Fin d → ℤ) :
    (unitCubeEmbed c : (Fin d → Bool) → (Fin d → ℤ)) =
      fun v i ↦ c i + if v i then 1 else 0 := rfl

@[simp, grind =]
theorem unitCubeEmbed_apply {d : ℕ} (c : Fin d → ℤ) (v : Fin d → Bool) :
    unitCubeEmbed c v = fun i ↦ c i + if v i then 1 else 0 := rfl

namespace BasedGridMap

/-- The singular `d`-cube obtained by restricting a based grid map `α` along the unit cube
anchored at `c : Fin d → ℤ`. -/
@[expose] def unitCube (α : BasedGridMap G d v₀) (c : Fin d → ℤ) : SingularCube G d :=
  α.toGraphMap.comp (GraphMap.ofHom (unitCubeEmbed c).toHom)

/-- Definitional expansion of `PaperLib.SimpleGraph.BasedGridMap.unitCube`. -/
theorem unitCube_def (α : BasedGridMap G d v₀) (c : Fin d → ℤ) :
    α.unitCube c = α.toGraphMap.comp (GraphMap.ofHom (unitCubeEmbed c).toHom) := rfl

@[simp, grind =]
theorem unitCube_apply (α : BasedGridMap G d v₀) (c : Fin d → ℤ) (v : Fin d → Bool) :
    α.unitCube c v = α (unitCubeEmbed c v) := rfl

end BasedGridMap

namespace GridHomotopy

variable {α β : BasedGridMap G d v₀} {m : ℕ}

/-- The time-`t` slice of a grid homotopy `h : GridHomotopy α β m`, as a `BasedGridMap G d v₀`. -/
@[expose] def slice (h : GridHomotopy α β m) (t : Fin (m + 1)) : BasedGridMap G d v₀ where
  toGraphMap := h.toGraphMap.comp
    (GraphMap.ofHom ((intLatticeGraph d).boxProdLeft (pathGraph (m + 1)) t).toHom)
  stabilizes := by
    obtain ⟨N, hN⟩ := h.stabilizes
    exact ⟨N, fun x hx ↦ hN x t hx⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.GridHomotopy.slice`. -/
theorem slice_def (h : GridHomotopy α β m) (t : Fin (m + 1)) :
    h.slice t =
      ⟨h.toGraphMap.comp
        (GraphMap.ofHom ((intLatticeGraph d).boxProdLeft (pathGraph (m + 1)) t).toHom),
        ⟨h.stabilizes.choose, fun x hx ↦ h.stabilizes.choose_spec x t hx⟩⟩ := rfl

@[simp, grind =]
theorem slice_apply (h : GridHomotopy α β m) (t : Fin (m + 1)) (x : Fin d → ℤ) :
    h.slice t x = h (x, t) := rfl

/-- Initial time-`0` slice of a grid homotopy equals `α`. -/
@[simp, grind =]
theorem slice_zero (h : GridHomotopy α β m) : h.slice 0 = α :=
  BasedGridMap.ext_apply fun x ↦ h.apply_zero x

/-- Terminal time-`Fin.last m` slice of a grid homotopy equals `β`. -/
@[simp, grind =]
theorem slice_last (h : GridHomotopy α β m) : h.slice (Fin.last m) = β :=
  BasedGridMap.ext_apply fun x ↦ h.apply_last x

/-- The unit `d`-cube at lattice anchor `c` on the time-`t` slice of `h`. -/
@[expose] def sliceCube (h : GridHomotopy α β m) (c : Fin d → ℤ) (t : Fin (m + 1)) :
    SingularCube G d :=
  (h.slice t).unitCube c

/-- Definitional expansion of `PaperLib.SimpleGraph.GridHomotopy.sliceCube`. -/
theorem sliceCube_def (h : GridHomotopy α β m) (c : Fin d → ℤ) (t : Fin (m + 1)) :
    h.sliceCube c t = (h.slice t).unitCube c := rfl

@[simp, grind =]
theorem sliceCube_apply (h : GridHomotopy α β m) (c : Fin d → ℤ) (t : Fin (m + 1))
    (v : Fin d → Bool) :
    h.sliceCube c t v = h (unitCubeEmbed c v, t) := rfl

/-- Initial time-`0` slice cube of a grid homotopy equals `α.unitCube c`. -/
@[simp, grind =]
theorem sliceCube_zero (h : GridHomotopy α β m) (c : Fin d → ℤ) :
    h.sliceCube c 0 = α.unitCube c := by
  simp [sliceCube_def]

/-- Terminal time-`Fin.last m` slice cube of a grid homotopy equals `β.unitCube c`. -/
@[simp, grind =]
theorem sliceCube_last (h : GridHomotopy α β m) (c : Fin d → ℤ) :
    h.sliceCube c (Fin.last m) = β.unitCube c := by
  simp [sliceCube_def]

private lemma cube_map_rel {d m : ℕ} (c : Fin d → ℤ) (t : Fin m)
    {u v : Fin (d + 1) → Bool} (hadj : (hypercubeGraph (d + 1)).Adj u v) :
    ((intLatticeGraph d) □ pathGraph (m + 1)).Adj
      (fun i : Fin d ↦ c i + if u i.castSucc then 1 else 0,
        if u (Fin.last d) then t.succ else t.castSucc)
      (fun i : Fin d ↦ c i + if v i.castSucc then 1 else 0,
        if v (Fin.last d) then t.succ else t.castSucc) := by
  rw [hypercubeGraph_adj] at hadj
  obtain ⟨k, hne, heq⟩ := hadj
  rw [boxProd_adj]
  by_cases hk : k = Fin.last d
  · subst hk
    right
    refine ⟨?_, funext fun i ↦ ?_⟩
    · rw [pathGraph_adj]
      cases hu : u (Fin.last d) <;> cases hv : v (Fin.last d) <;> simp_all
    · dsimp only
      rw [heq i.castSucc (Fin.castSucc_ne_last i)]
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
    left
    refine ⟨?_, ?_⟩
    · have hadj_d : (hypercubeGraph d).Adj (fun j ↦ u j.castSucc) (fun j ↦ v j.castSucc) := by
        rw [hypercubeGraph_adj]
        exact ⟨i, hne, fun j hj ↦ heq j.castSucc (fun h ↦ hj (Fin.castSucc_inj.mp h))⟩
      exact (unitCubeEmbed c).map_rel_iff.mpr hadj_d
    · dsimp only
      rw [heq (Fin.last d) (Fin.castSucc_lt_last i).ne']

/-- The singular `(d + 1)`-dimensional homotopy prism cube of `h : GridHomotopy α β m` at
spatial anchor `c : Fin d → ℤ` and time step `t : Fin m`. -/
@[expose] def cube (h : GridHomotopy α β m) (c : Fin d → ℤ) (t : Fin m) :
    SingularCube G (d + 1) where
  toFun v :=
    h (fun i : Fin d ↦ c i + if v i.castSucc then 1 else 0,
      if v (Fin.last d) then t.succ else t.castSucc)
  map_rel' {_ _} hadj := by exact h.map_adj_or_eq (cube_map_rel c t hadj)

@[simp, grind =]
theorem cube_apply (h : GridHomotopy α β m) (c : Fin d → ℤ) (t : Fin m)
    (v : Fin (d + 1) → Bool) :
    h.cube c t v =
      h (fun i : Fin d ↦ c i + if v i.castSucc then 1 else 0,
        if v (Fin.last d) then t.succ else t.castSucc) := rfl

/-- The initial temporal face `Fin.last d` at `false` of `h.cube c t` equals the time slice
cube at `t.castSucc`. -/
theorem cube_face_last_false (h : GridHomotopy α β m) (c : Fin d → ℤ) (t : Fin m) :
    (h.cube c t).face (Fin.last d) false = h.sliceCube c t.castSucc := by
  refine GraphMap.ext_apply fun v ↦ ?_
  simp

/-- The terminal temporal face `Fin.last d` at `true` of `h.cube c t` equals the time slice
cube at `t.succ`. -/
theorem cube_face_last_true (h : GridHomotopy α β m) (c : Fin d → ℤ) (t : Fin m) :
    (h.cube c t).face (Fin.last d) true = h.sliceCube c t.succ := by
  refine GraphMap.ext_apply fun v ↦ ?_
  simp

/-- Adjacent spatial face cancellation: the upper face `i.castSucc` at `true` of `h.cube c t`
equals the lower face `i.castSucc` at `false` of the shifted cube
`h.cube (c + intAxisPoint d i 1) t`. -/
theorem cube_face_castSucc_true (h : GridHomotopy α β m) (c : Fin d → ℤ) (t : Fin m)
    (i : Fin d) :
    (h.cube c t).face i.castSucc true =
      (h.cube (c + intAxisPoint d i 1) t).face i.castSucc false := by
  refine GraphMap.ext_apply fun v ↦ ?_
  simp only [SingularCube.face_apply, cube_apply]
  congr 1
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · dsimp only
    by_cases hji : j = i
    · subst hji
      simp
    · have hne : j.castSucc ≠ i.castSucc := fun hEq ↦ hji (Fin.castSucc_inj.mp hEq)
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
      have hk_eval (dir : Bool) :
          Fin.insertNth (α := fun _ ↦ Bool) i.castSucc dir v j.castSucc = v k := by
        rw [← hk, Fin.insertNth_apply_succAbove]
      rw [hk_eval true, hk_eval false]
      simp [hji]
  · dsimp only
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Fin.castSucc_lt_last i).ne'
    have hk_last (dir : Bool) :
        Fin.insertNth (α := fun _ ↦ Bool) i.castSucc dir v (Fin.last d) = v k := by
      rw [← hk, Fin.insertNth_apply_succAbove]
    rw [hk_last true, hk_last false]

end GridHomotopy

end UnitCubes

/-! ### Box stabilization, support finiteness, and boundary faces -/

section BoxStabilization

variable {V : Type*} {G : _root_.SimpleGraph V} {d : ℕ} {v₀ : V}

/-- The finite integer box of unit-cube anchors `c : Fin d → ℤ` whose translated unit cubes may
contain lattice points with $\ell_\infty$ norm strictly below `N`. -/
@[expose] def cubeBox (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-((N : ℤ) + 1)) (N : ℤ)

/-- Definitional expansion of `PaperLib.SimpleGraph.cubeBox`. -/
theorem cubeBox_def (d N : ℕ) :
    cubeBox d N = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-((N : ℤ) + 1)) (N : ℤ) := rfl

@[grind =]
theorem mem_cubeBox_iff {d N : ℕ} {c : Fin d → ℤ} :
    c ∈ cubeBox d N ↔ ∀ i : Fin d, -((N : ℤ) + 1) ≤ c i ∧ c i ≤ N := by
  simp [cubeBox_def]

/-- Whenever `α` stabilizes to `v₀` at $\ell_\infty$ radius `N`, any unit cube anchored outside
`cubeBox d N` is identically constant equal to `v₀`. -/
theorem unitCube_eq_const_of_notMem_cubeBox {α : BasedGridMap G d v₀} {N : ℕ}
    (hN : ∀ x : Fin d → ℤ, N ≤ intLInfNorm x → α x = v₀)
    {c : Fin d → ℤ} (hc : c ∉ cubeBox d N) (v : Fin d → Bool) :
    α.unitCube c v = v₀ := by
  rw [mem_cubeBox_iff] at hc
  push Not at hc
  obtain ⟨i, hi⟩ := hc
  have hi_bounds : c i < -((N : ℤ) + 1) ∨ (N : ℤ) < c i := by
    by_cases hle : -((N : ℤ) + 1) ≤ c i
    · exact Or.inr (hi hle)
    · exact Or.inl (lt_of_not_ge hle)
  have hcoord : N ≤ (unitCubeEmbed c v i).natAbs := by
    simp only [unitCubeEmbed_apply]
    cases hv : v i <;> omega
  have hnorm : N ≤ intLInfNorm (unitCubeEmbed c v) :=
    hcoord.trans (natAbs_le_intLInfNorm (unitCubeEmbed c v) i)
  rw [BasedGridMap.unitCube_apply]
  exact hN (unitCubeEmbed c v) hnorm

private lemma not_isSupportedBy_of_forall_eq {σ : SingularCube G d} {S : Set V}
    (hS : S.Nontrivial) (hconst : ∀ v : Fin d → Bool, σ v = v₀) : ¬ σ.IsSupportedBy S := by
  intro hsupp
  obtain ⟨a, ha, b, hb, hab⟩ := hS
  rw [SingularCube.isSupportedBy_iff] at hsupp
  rw [← hsupp] at ha hb
  obtain ⟨va, hva⟩ := ha
  obtain ⟨vb, hvb⟩ := hb
  rw [hconst va] at hva
  rw [hconst vb] at hvb
  exact hab (hva.symm.trans hvb)

/-- Every unit cube of `α` supported by a nontrivial vertex set `S` has its anchor inside
`cubeBox d N` for any stabilization radius `N` of `α`. -/
theorem unitCube_supportedBy_subset_cubeBox {α : BasedGridMap G d v₀} {N : ℕ}
    (hN : ∀ x : Fin d → ℤ, N ≤ intLInfNorm x → α x = v₀)
    {S : Set V} (hS : S.Nontrivial) :
    {c : Fin d → ℤ | (α.unitCube c).IsSupportedBy S} ⊆ (cubeBox d N : Set (Fin d → ℤ)) := by
  intro c hc
  by_contra hnot
  exact not_isSupportedBy_of_forall_eq hS (unitCube_eq_const_of_notMem_cubeBox hN hnot) hc

/-- Only finitely many lattice anchors `c : Fin d → ℤ` produce unit cubes of `α` supported by a
nontrivial vertex set `S`. -/
theorem finite_unitCube_supportedBy (α : BasedGridMap G d v₀) {S : Set V} (hS : S.Nontrivial) :
    Set.Finite {c : Fin d → ℤ | (α.unitCube c).IsSupportedBy S} := by
  obtain ⟨N, hN⟩ := α.stabilizes
  exact (cubeBox d N).finite_toSet.subset (unitCube_supportedBy_subset_cubeBox hN hS)

/-- Shifting a point `c ∈ cubeBox d N` backward along axis `i` preserves membership in
`cubeBox d N` provided `-(N : ℤ) ≤ c i`. -/
theorem sub_intAxisPoint_mem_cubeBox {d N : ℕ} {c : Fin d → ℤ} (hc : c ∈ cubeBox d N)
    {i : Fin d} (hi : -(N : ℤ) ≤ c i) :
    c - intAxisPoint d i 1 ∈ cubeBox d N := by
  rw [mem_cubeBox_iff] at hc ⊢
  intro j; have hj := hc j
  by_cases hji : j = i
  · subst hji; simp only [Pi.sub_apply, intAxisPoint_apply, ↓reduceIte]; omega
  · simp only [Pi.sub_apply, intAxisPoint_apply, hji, ↓reduceIte, sub_zero]
    exact hj

/-- Shifting a point `c ∈ cubeBox d N` forward along axis `i` preserves membership in
`cubeBox d N` provided `c i < (N : ℤ)`. -/
theorem add_intAxisPoint_mem_cubeBox {d N : ℕ} {c : Fin d → ℤ} (hc : c ∈ cubeBox d N)
    {i : Fin d} (hi : c i < (N : ℤ)) :
    c + intAxisPoint d i 1 ∈ cubeBox d N := by
  rw [mem_cubeBox_iff] at hc ⊢
  intro j; have hj := hc j
  by_cases hji : j = i
  · subst hji; simp only [Pi.add_apply, intAxisPoint_apply, ↓reduceIte]; omega
  · simp only [Pi.add_apply, intAxisPoint_apply, hji, ↓reduceIte, add_zero]
    exact hj

namespace GridHomotopy

variable {α β : BasedGridMap G d v₀} {m : ℕ}

private lemma cube_face_castSucc_eq_const_aux (h : GridHomotopy α β m) {N : ℕ}
    (hN : ∀ (x : Fin d → ℤ) (s : Fin (m + 1)), N ≤ intLInfNorm x → h (x, s) = v₀)
    {c : Fin d → ℤ} (t : Fin m) {i : Fin d} (dir : Bool)
    (hdir : N ≤ (c i + if dir then (1 : ℤ) else 0).natAbs) (v : Fin d → Bool) :
    ((h.cube c t).face i.castSucc dir) v = v₀ := by
  simp only [SingularCube.face_apply, cube_apply]
  let x : Fin d → ℤ := fun j ↦
    c j + if Fin.insertNth (α := fun _ ↦ Bool) i.castSucc dir v j.castSucc then 1 else 0
  change h (x, _) = v₀
  refine hN x _ ?_
  have hi : N ≤ (x i).natAbs := by
    simpa [x, Fin.insertNth_apply_same] using hdir
  exact hi.trans (natAbs_le_intLInfNorm x i)

/-- On the lower boundary `c i = -((N : ℤ) + 1)` of `cubeBox d N`, the lower `i`-th spatial face
of `h.cube c t` is constantly equal to the basepoint `v₀`. -/
theorem cube_face_castSucc_false_eq_const (h : GridHomotopy α β m) {N : ℕ}
    (hN : ∀ (x : Fin d → ℤ) (s : Fin (m + 1)), N ≤ intLInfNorm x → h (x, s) = v₀)
    {c : Fin d → ℤ} (t : Fin m) {i : Fin d} (hc : c i = -((N : ℤ) + 1)) (v : Fin d → Bool) :
    ((h.cube c t).face i.castSucc false) v = v₀ :=
  cube_face_castSucc_eq_const_aux h hN t false (by simp [hc]; omega) v

/-- On the upper boundary `c i = (N : ℤ)` of `cubeBox d N`, the upper `i`-th spatial face of
`h.cube c t` is constantly equal to the basepoint `v₀`. -/
theorem cube_face_castSucc_true_eq_const (h : GridHomotopy α β m) {N : ℕ}
    (hN : ∀ (x : Fin d → ℤ) (s : Fin (m + 1)), N ≤ intLInfNorm x → h (x, s) = v₀)
    {c : Fin d → ℤ} (t : Fin m) {i : Fin d} (hc : c i = (N : ℤ)) (v : Fin d → Bool) :
    ((h.cube c t).face i.castSucc true) v = v₀ :=
  cube_face_castSucc_eq_const_aux h hN t true (by simp [hc]; omega) v

/-- On the lower boundary `c i = -((N : ℤ) + 1)`, the lower `i`-th spatial face of `h.cube c t`
cannot be supported by any nontrivial vertex set `S`. -/
theorem cube_face_castSucc_false_not_supportedBy (h : GridHomotopy α β m) {N : ℕ}
    (hN : ∀ (x : Fin d → ℤ) (s : Fin (m + 1)), N ≤ intLInfNorm x → h (x, s) = v₀)
    {S : Set V} (hS : S.Nontrivial) {c : Fin d → ℤ} (t : Fin m) {i : Fin d}
    (hc : c i = -((N : ℤ) + 1)) :
    ¬ ((h.cube c t).face i.castSucc false).IsSupportedBy S :=
  not_isSupportedBy_of_forall_eq hS (h.cube_face_castSucc_false_eq_const hN t hc)

/-- On the upper boundary `c i = (N : ℤ)`, the upper `i`-th spatial face of `h.cube c t` cannot
be supported by any nontrivial vertex set `S`. -/
theorem cube_face_castSucc_true_not_supportedBy (h : GridHomotopy α β m) {N : ℕ}
    (hN : ∀ (x : Fin d → ℤ) (s : Fin (m + 1)), N ≤ intLInfNorm x → h (x, s) = v₀)
    {S : Set V} (hS : S.Nontrivial) {c : Fin d → ℤ} (t : Fin m) {i : Fin d}
    (hc : c i = (N : ℤ)) :
    ¬ ((h.cube c t).face i.castSucc true).IsSupportedBy S :=
  not_isSupportedBy_of_forall_eq hS (h.cube_face_castSucc_true_eq_const hN t hc)

/-- Boundary-face non-support and interior-neighbor box membership for homotopy prism cubes inside
`cubeBox d N`: outer boundary faces at `c i = -(N + 1)` and `c i = N` fail to be supported by any
nontrivial set `S`, while interior steps stay inside `cubeBox d N`. -/
theorem cube_face_not_supportedBy_of_boundary (h : GridHomotopy α β m) {N : ℕ}
    (hN : ∀ (x : Fin d → ℤ) (s : Fin (m + 1)), N ≤ intLInfNorm x → h (x, s) = v₀)
    {S : Set V} (hS : S.Nontrivial) {c : Fin d → ℤ} (hc : c ∈ cubeBox d N)
    (t : Fin m) (i : Fin d) :
    (c i = -((N : ℤ) + 1) → ¬ ((h.cube c t).face i.castSucc false).IsSupportedBy S) ∧
    (c i = (N : ℤ) → ¬ ((h.cube c t).face i.castSucc true).IsSupportedBy S) ∧
    (-(N : ℤ) ≤ c i → c - intAxisPoint d i 1 ∈ cubeBox d N) ∧
    (c i < (N : ℤ) → c + intAxisPoint d i 1 ∈ cubeBox d N) :=
  ⟨fun hci ↦ h.cube_face_castSucc_false_not_supportedBy hN hS t hci,
   fun hci ↦ h.cube_face_castSucc_true_not_supportedBy hN hS t hci,
   fun hci ↦ sub_intAxisPoint_mem_cubeBox hc hci,
   fun hci ↦ add_intAxisPoint_mem_cubeBox hc hci⟩

end GridHomotopy

end BoxStabilization

/-! ### Concrete examples (under standard Lean axioms) -/

section Examples

private def hypercubeTwoLoopVertex (n : ℤ) : Fin 2 → Bool :=
  if n ≤ 0 then fun _ ↦ false
  else if n = 1 then fun i ↦ decide (i = 0)
  else if n = 2 then fun _ ↦ true
  else if n = 3 then fun i ↦ decide (i = 1)
  else fun _ ↦ false

private lemma hypercubeTwoLoopVertex_step (n : ℤ) :
    (hypercubeGraph 2).Adj (hypercubeTwoLoopVertex n) (hypercubeTwoLoopVertex (n + 1)) ∨
      hypercubeTwoLoopVertex n = hypercubeTwoLoopVertex (n + 1) := by
  have hsplit : n < 0 ∨ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
  rcases hsplit with h | rfl | rfl | rfl | rfl | h
  · exact Or.inr (by simp [hypercubeTwoLoopVertex, show n ≤ 0 by omega, show n + 1 ≤ 0 by omega])
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr (by simp only [hypercubeTwoLoopVertex]; split_ifs <;> first | rfl | omega)

-- Concrete `d = 0` discrete homotopy example on the edgeless two-vertex graph
-- `⊥ : SimpleGraph (Fin 2)`: the constant map at `1` stabilizes vacuously at `N = 1` on
-- `Fin 0 → ℤ` and represents a nonzero element of `DiscreteHomotopy (⊥ : SimpleGraph (Fin 2)) 0 0`.
example :
    ∃ α : BasedGridMap (⊥ : _root_.SimpleGraph (Fin 2)) 0 0,
      (∀ x : Fin 0 → ℤ, α x = 1) ∧
        ¬ DiscreteHomotopic α (BasedGridMap.const (⊥ : _root_.SimpleGraph (Fin 2)) 0 0) ∧
        (⟦α⟧ : DiscreteHomotopy (⊥ : _root_.SimpleGraph (Fin 2)) 0 0) ≠ 0 := by
  have hstab : ∃ N : ℕ, ∀ x : Fin 0 → ℤ,
      N ≤ intLInfNorm x →
        GraphMap.const (intLatticeGraph 0) (⊥ : _root_.SimpleGraph (Fin 2)) 1 x = 0 := by
    refine ⟨1, fun x hx ↦ ?_⟩
    have hnorm : intLInfNorm x = 0 := by
      rw [intLInfNorm_def]; simp
    omega
  let α : BasedGridMap (⊥ : _root_.SimpleGraph (Fin 2)) 0 0 :=
    ⟨GraphMap.const (intLatticeGraph 0) (⊥ : _root_.SimpleGraph (Fin 2)) 1, hstab⟩
  refine ⟨α, fun _ ↦ rfl, ?_, ?_⟩
  · rintro ⟨m, ⟨hm⟩⟩
    have h10 : (1 : Fin 2) = 0 := DFunLike.congr_fun (GridHomotopy.eq_of_bot hm) 0
    exact absurd h10 (by decide)
  · intro hzero
    rw [discreteHomotopy_mk_eq_zero_iff] at hzero
    obtain ⟨m, ⟨hm⟩⟩ := hzero
    have h10 : (1 : Fin 2) = 0 := DFunLike.congr_fun (GridHomotopy.eq_of_bot hm) 0
    exact absurd h10 (by decide)

-- Concrete `d = 1` based grid-map example on the $2$-cube `hypercubeGraph 2`: a $4$-step based
-- loop traversing the square `(false, false) → (true, false) → (true, true) → (false, true) →
-- (false, false)` over `[0, 4]`, constant `(false, false)` outside `[1, 3]`, surjective onto `Q_2`,
-- and having a nondegenerate unit cube at `0`.
example :
    ∃ α : BasedGridMap (hypercubeGraph 2) 1 (fun _ ↦ false),
      (∀ x : Fin 1 → ℤ, (x 0 ≤ 0 ∨ 4 ≤ x 0) → α x = fun _ ↦ false) ∧
        Set.range α = Set.univ ∧
        α.unitCube 0 (fun _ ↦ false) ≠ α.unitCube 0 (fun _ ↦ true) ∧
        ¬ (α.unitCube 0).IsDegenerate := by
  let g : GraphMap (intLatticeGraph 1) (hypercubeGraph 2) :=
    ⟨fun x ↦ hypercubeTwoLoopVertex (x 0), by
      intro x y hadj
      rw [intLatticeGraph_adj] at hadj
      have habs : |x 0 - y 0| = 1 := by simpa using hadj
      have hcases : y 0 = x 0 + 1 ∨ x 0 = y 0 + 1 := by
        rcases abs_cases (x 0 - y 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      rcases hcases with hy | hx
      · rw [hy]; exact hypercubeTwoLoopVertex_step (x 0)
      · rw [hx]; exact (hypercubeTwoLoopVertex_step (y 0)).elim
          (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)⟩
  have hstab : ∃ N : ℕ, ∀ x : Fin 1 → ℤ, N ≤ intLInfNorm x → g x = fun _ ↦ false := by
    refine ⟨4, fun x hx ↦ ?_⟩
    have hnorm : intLInfNorm x = (x 0).natAbs := by
      rw [intLInfNorm_def]; simp
    have hcoord : 4 ≤ (x 0).natAbs := hnorm ▸ hx
    rcases (by omega : x 0 ≤ 0 ∨ 4 ≤ x 0) with hle | hge
    · simp [g, hypercubeTwoLoopVertex, hle]
    · simp only [g, GraphMap.coe_mk, hypercubeTwoLoopVertex]; split_ifs <;> first | rfl | omega
  let α : BasedGridMap (hypercubeGraph 2) 1 (fun _ ↦ false) := ⟨g, hstab⟩
  refine ⟨α, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with hle | hge
    · simp [α, g, hypercubeTwoLoopVertex, hle]
    · simp only [α, g, BasedGridMap.coe_mk, GraphMap.coe_mk, hypercubeTwoLoopVertex]
      split_ifs <;> first | rfl | omega
  · refine Set.eq_univ_iff_forall.mpr fun w ↦ ?_
    cases hw0 : w 0 <;> cases hw1 : w 1
    · exact ⟨fun _ ↦ 0, by ext i; fin_cases i <;> simp [α, g, hypercubeTwoLoopVertex, hw0, hw1]⟩
    · exact ⟨fun _ ↦ 3, by ext i; fin_cases i <;> simp [α, g, hypercubeTwoLoopVertex, hw0, hw1]⟩
    · exact ⟨fun _ ↦ 1, by ext i; fin_cases i <;> simp [α, g, hypercubeTwoLoopVertex, hw0, hw1]⟩
    · exact ⟨fun _ ↦ 2, by ext i; fin_cases i <;> simp [α, g, hypercubeTwoLoopVertex, hw0, hw1]⟩
  · intro heq
    have h0 := congrFun heq 0
    simp [α, g, hypercubeTwoLoopVertex] at h0
  · rw [SingularCube.isDegenerate_iff]
    rintro ⟨i, hi⟩
    have h0 := congrFun (hi (fun _ ↦ false)) 0
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    simp [α, g, hypercubeTwoLoopVertex] at h0

end Examples

end SimpleGraph

end PaperLib

