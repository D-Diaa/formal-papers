module

public import PaperLib.Combinatorics.Grid.ArchimedeanGrid.SemiregularGrids
public import PaperLib.Combinatorics.Grid.ArchimedeanGrid.TruncatedGrids
import PaperLib.Combinatorics.SimpleGraph.IdentifyingCode.Periodic

/-!
# Quadratic Ball Growth, Slow Growth, and Twin-Freeness of the Eleven Archimedean Grids

This module establishes exact asymptotic quadratic closed-ball volume growth, uniform two-sided
quadratic ball bounds, the slow growth property (`SimpleGraph.HasSlowGrowth`), and the unified
slow-growth and twin-freeness classification across all eleven Euclidean Archimedean grids:

1. **Vertex-transitive ball-volume invariance and uniform quadratic bounds**:
   `PaperLib.SimpleGraph.IsVertexTransitive.ncard_closedBallSet_eq` shows that `|N_r[w]|` is
   independent of the center `w` on any vertex-transitive graph, and
   `PaperLib.SimpleGraph.IsVertexTransitive.exists_closedBallSet_quadratic_bounds` derives uniform
   constants `0 < c₁ ≤ c₂` satisfying `c₁ * r^2 ≤ |N_r[w]| ≤ c₂ * r^2` for all `w` and `r ≥ 1`
   from asymptotic quadratic ball area `|N_r[w]| / r^2 → c > 0`.
2. **Exact quadratic ball volume growth and slow growth on the ten non-square Archimedean grids**:
   realizing each grid via a `ℤ × ℤ`-periodic model (`PaperLib.SimpleGraph.IsZ2Periodic`) and
   applying `PaperLib.SimpleGraph.hasSlowGrowth_of_iso_z2Periodic`, we prove
   `*_quadratic_ball_growth` and `*_hasSlowGrowth` for
   `PaperLib.SimpleGraph.triangularLatticeGraph` ($3^6$),
   `PaperLib.SimpleGraph.hexagonalGrid` ($6^3$),
   `PaperLib.SimpleGraph.trihexagonalGrid` ($3.6.3.6$),
   `PaperLib.SimpleGraph.snubHexagonalGrid` ($3^4.6$),
   `PaperLib.SimpleGraph.elongatedTriangularGrid` ($3^3.4^2$),
   `PaperLib.SimpleGraph.snubSquareGrid` ($3^2.4.3.4$),
   `PaperLib.SimpleGraph.rhombitrihexagonalGrid` ($3.4.6.4$),
   `PaperLib.SimpleGraph.truncatedHexagonalGrid` ($3.12.12$),
   `PaperLib.SimpleGraph.truncatedSquareGrid` ($4.8.8$), and
   `PaperLib.SimpleGraph.truncatedTrihexagonalGrid` ($4.6.12$).
3. **Unified eleven-grid summary (`PaperLib.SimpleGraph.archimedeanGrids_slowGrowth_twinFree`)**:
   combines the ten slow-growth theorems above with
   `PaperLib.SimpleGraph.hasSlowGrowth_intLatticeGraph_two` on `SimpleGraph.intLatticeGraph 2`
   ($4^4$) and the eleven twin-freeness theorems to bundle `SimpleGraph.HasSlowGrowth` and
   `SimpleGraph.IsClosedTwinFree` across all eleven Archimedean grids.

## Main declarations

* Vertex-transitive closed-ball bounds:
  `PaperLib.SimpleGraph.IsVertexTransitive.ncard_closedBallSet_eq`,
  `PaperLib.SimpleGraph.IsVertexTransitive.exists_closedBallSet_quadratic_bounds`.
* Triangular-lattice induced grids ($3^6$, $6^3$, $3.6.3.6$, $3^4.6$):
  `PaperLib.SimpleGraph.triangularLatticeGraph_quadratic_ball_growth`,
  `PaperLib.SimpleGraph.triangularLatticeGraph_hasSlowGrowth`,
  `PaperLib.SimpleGraph.hexagonalGrid_quadratic_ball_growth`,
  `PaperLib.SimpleGraph.hexagonalGrid_hasSlowGrowth`,
  `PaperLib.SimpleGraph.trihexagonalGrid_quadratic_ball_growth`,
  `PaperLib.SimpleGraph.trihexagonalGrid_hasSlowGrowth`,
  `PaperLib.SimpleGraph.snubHexagonalGrid_quadratic_ball_growth`,
  `PaperLib.SimpleGraph.snubHexagonalGrid_hasSlowGrowth`.
* Semiregular lattice grids ($3^3.4^2$, $3^2.4.3.4$, $3.4.6.4$):
  `PaperLib.SimpleGraph.elongatedTriangularGrid_quadratic_ball_growth`,
  `PaperLib.SimpleGraph.elongatedTriangularGrid_hasSlowGrowth`,
  `PaperLib.SimpleGraph.snubSquareGrid_quadratic_ball_growth`,
  `PaperLib.SimpleGraph.snubSquareGrid_hasSlowGrowth`,
  `PaperLib.SimpleGraph.rhombitrihexagonalGrid_quadratic_ball_growth`,
  `PaperLib.SimpleGraph.rhombitrihexagonalGrid_hasSlowGrowth`.
* Truncated cubic grids ($3.12.12$, $4.8.8$, $4.6.12$) and eleven-grid summary:
  `PaperLib.SimpleGraph.truncatedHexagonalGrid_quadratic_ball_growth`,
  `PaperLib.SimpleGraph.truncatedHexagonalGrid_hasSlowGrowth`,
  `PaperLib.SimpleGraph.truncatedSquareGrid_quadratic_ball_growth`,
  `PaperLib.SimpleGraph.truncatedSquareGrid_hasSlowGrowth`,
  `PaperLib.SimpleGraph.truncatedTrihexagonalGrid_quadratic_ball_growth`,
  `PaperLib.SimpleGraph.truncatedTrihexagonalGrid_hasSlowGrowth`,
  `PaperLib.SimpleGraph.archimedeanGrids_slowGrowth_twinFree`.

## References

* J. H. Conway and N. J. A. Sloane, "Low-dimensional lattices. VII. Coordination sequences",
  *Proc. R. Soc. Lond. A* 453 (1997), 2369–2389 (DOI: 10.1098/rspa.1997.0126).
* Michael Baake and Uwe Grimm, "Coordination sequences for root lattices and related graphs",
  *Z. Kristallogr.* 212 (1997), 253–256 (DOI: 10.1524/zkri.1997.212.4.253).
* Paul N. Suding and Robert M. Ziff, "Site percolation thresholds for Archimedean lattices",
  *Phys. Rev. E* 60 (1999), 275–283 (DOI: 10.1103/physreve.60.275).
* Jiří Matoušek, *Lectures on Discrete Geometry*, Springer, 2002 (DOI: 10.1007/978-1-4613-0039-7).
* Béla Bollobás, *Modern Graph Theory*, Springer, 1998 (DOI: 10.1007/978-1-4612-0619-4).
-/

public section

namespace PaperLib

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Vertex-Transitive Closed-Ball Volume Invariance and Uniform Quadratic Bounds -/

section VertexTransitiveQuadraticBounds

/-- On any vertex-transitive simple graph `G`, the closed metric-ball cardinality
`(G.closedBallSet u r).ncard` is independent of the center vertex `u`. -/
theorem IsVertexTransitive.ncard_closedBallSet_eq {V : Type*} {G : _root_.SimpleGraph V}
    (hvt : G.IsVertexTransitive) (u v : V) (r : ℕ) :
    (G.closedBallSet u r).ncard = (G.closedBallSet v r).ncard := by
  obtain ⟨e, rfl⟩ := hvt u v
  rw [← e.image_closedBallSet u r, Set.ncard_image_of_injective _ e.injective]

/-- On any vertex-transitive slow-growth graph whose closed metric balls satisfy
`|N_r[w]| / r^2 → c` with `c > 0`, there exist uniform constants `0 < c₁ ≤ c₂` such that
`c₁ * r^2 ≤ |N_r[w]| ≤ c₂ * r^2` for every vertex `w` and every radius `1 ≤ r`. -/
theorem IsVertexTransitive.exists_closedBallSet_quadratic_bounds {V : Type*}
    {G : _root_.SimpleGraph V}
    (hvt : G.IsVertexTransitive) (hsg : G.HasSlowGrowth)
    (hquad : ∃ c : ℝ, 0 < c ∧ ∀ w : V,
      Filter.Tendsto (fun r : ℕ ↦ ((G.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
        Filter.atTop (nhds c)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ (w : V) (r : ℕ), 1 ≤ r →
      c₁ * (r : ℝ) ^ 2 ≤ ((G.closedBallSet w r).ncard : ℝ) ∧
        ((G.closedBallSet w r).ncard : ℝ) ≤ c₂ * (r : ℝ) ^ 2 := by
  obtain ⟨w₀⟩ := hsg.connected.nonempty
  obtain ⟨c, hc, htend⟩ := hquad
  have hev : ∀ᶠ r : ℕ in Filter.atTop,
      ((G.closedBallSet w₀ r).ncard : ℝ) / (r : ℝ) ^ 2 ∈ Set.Ioo (c / 2) (2 * c) :=
    (htend w₀).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev
  let R : ℕ := max 1 R₀
  have hR_pos : (0 : ℝ) < (R : ℝ) ^ 2 := by
    have : 1 ≤ R := le_max_left 1 R₀
    positivity
  let M : ℝ := ((G.closedBallSet w₀ R).ncard : ℝ)
  let c₁ : ℝ := min (c / 2) (1 / (R : ℝ) ^ 2)
  let c₂ : ℝ := max (2 * c) M
  have hc₁_pos : 0 < c₁ := lt_min (half_pos hc) (div_pos one_pos hR_pos)
  have hc₁_le_c₂ : c₁ ≤ c₂ :=
    (min_le_left _ _).trans ((by linarith : c / 2 ≤ 2 * c).trans (le_max_left _ _))
  refine ⟨c₁, c₂, hc₁_pos, hc₁_le_c₂, fun w r hr ↦ ?_⟩
  rw [IsVertexTransitive.ncard_closedBallSet_eq hvt w w₀ r]
  have hr_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  by_cases hge : R ≤ r
  · obtain ⟨hlo, hhi⟩ := hR₀ r ((le_max_right 1 R₀).trans hge)
    have hlo' : (c / 2) * (r : ℝ) ^ 2 ≤ ((G.closedBallSet w₀ r).ncard : ℝ) :=
      ((lt_div_iff₀ hr_pos).mp hlo).le
    have hhi' : ((G.closedBallSet w₀ r).ncard : ℝ) ≤ (2 * c) * (r : ℝ) ^ 2 :=
      ((div_lt_iff₀ hr_pos).mp hhi).le
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hr_pos.le).trans hlo',
      hhi'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_pos.le)⟩
  · have hle : r ≤ R := Nat.le_of_lt (not_le.mp hge)
    have h1_le_ncard : (1 : ℝ) ≤ ((G.closedBallSet w₀ r).ncard : ℝ) :=
      Nat.one_le_cast.mpr (hsg.ncard_closedBallSet_pos w₀ r)
    have hr_le_R : (r : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg r) (Nat.cast_le.mpr hle) 2
    have hlo : c₁ * (r : ℝ) ^ 2 ≤ ((G.closedBallSet w₀ r).ncard : ℝ) := calc
      c₁ * (r : ℝ) ^ 2 ≤ (1 / (R : ℝ) ^ 2) * (r : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hr_pos.le
      _ ≤ (1 / (R : ℝ) ^ 2) * (R : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hr_le_R (div_nonneg zero_le_one hR_pos.le)
      _ = 1 := one_div_mul_cancel hR_pos.ne'
      _ ≤ ((G.closedBallSet w₀ r).ncard : ℝ) := h1_le_ncard
    have hncard_le_M : ((G.closedBallSet w₀ r).ncard : ℝ) ≤ M :=
      Nat.cast_le.mpr (Set.ncard_le_ncard (G.closedBallSet_mono w₀ hle)
        (hsg.finite_closedBallSet w₀ R))
    have h1_le_r2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      nlinarith
    have hhi : ((G.closedBallSet w₀ r).ncard : ℝ) ≤ c₂ * (r : ℝ) ^ 2 := calc
      ((G.closedBallSet w₀ r).ncard : ℝ) ≤ M * 1 := by rw [mul_one]; exact hncard_le_M
      _ ≤ M * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1_le_r2 (Nat.cast_nonneg _)
      _ ≤ c₂ * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) hr_pos.le
    exact ⟨hlo, hhi⟩

end VertexTransitiveQuadraticBounds

/-! ### 2. Shared $\mathbb{Z}^2$-Periodic Growth Transfer Helpers -/

section PeriodicHelpers

private def comapPeriodicIso {V α : Type*} (G : SimpleGraph V) (e : ((ℤ × ℤ) × α) ≃ V) :
    G ≃g G.comap e where
  toEquiv := e.symm
  map_rel_iff' := by simp [comap_adj]

private lemma isZ2Periodic_comap_of_shiftIso {V α : Type*} {G : SimpleGraph V}
    (e : ((ℤ × ℤ) × α) ≃ V) (Φ : ℤ × ℤ → (G ≃g G))
    (hshift : ∀ (p t : ℤ × ℤ) (k : α), e (p + t, k) = Φ t (e (p, k))) :
    IsZ2Periodic (G.comap e) := by
  intro t u v
  rw [comap_adj, comap_adj, hshift u.1 t u.2, hshift v.1 t v.2]
  exact (Φ t).map_adj_iff

private lemma hasSlowGrowth_and_quadratic_of_periodicEquiv {V α : Type*} [Finite α] [Nonempty α]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    (e : ((ℤ × ℤ) × α) ≃ V) (Φ : ℤ × ℤ → (G ≃g G))
    (hshift : ∀ (p t : ℤ × ℤ) (k : α), e (p + t, k) = Φ t (e (p, k))) :
    G.HasSlowGrowth ∧
      ∃ c : ℝ, 0 < c ∧ ∀ w : V,
        Filter.Tendsto (fun r : ℕ ↦ ((G.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
          Filter.atTop (nhds c) := by
  let iso := comapPeriodicIso G e
  exact hasSlowGrowth_of_iso_z2Periodic iso (isZ2Periodic_comap_of_shiftIso e Φ hshift)
    (iso.connected_iff.mp hconn)
    (iso.isLocallyFinite_iff.mp (IsLocallyFinite.of_locallyFinite (G := G)))

private lemma hasSlowGrowth_and_quadratic_of_translateIso {α : Type*} [Finite α] [Nonempty α]
    {G : SimpleGraph ((ℤ × ℤ) × α)} [G.LocallyFinite] (hconn : G.Connected)
    (Φ : ℤ × ℤ → (G ≃g G))
    (hshift : ∀ (t : ℤ × ℤ) (u : (ℤ × ℤ) × α), Φ t u = (u.1 + t, u.2)) :
    G.HasSlowGrowth ∧
      ∃ c : ℝ, 0 < c ∧ ∀ w : (ℤ × ℤ) × α,
        Filter.Tendsto (fun r : ℕ ↦ ((G.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
          Filter.atTop (nhds c) := by
  have hper : IsZ2Periodic G := fun t u v ↦ by
    rw [← hshift t u, ← hshift t v]
    exact (Φ t).map_adj_iff
  exact hasSlowGrowth_of_iso_z2Periodic Iso.refl hper hconn
    (IsLocallyFinite.of_locallyFinite (G := G))

end PeriodicHelpers

/-! ### 3. Triangular-Lattice Induced Archimedean Grids ($3^6$, $6^3$, $3.6.3.6$, $3^4.6$) -/

section TriangularSubgridsGrowth

private lemma triangularLatticeGraph_growth_bundle :
    triangularLatticeGraph.HasSlowGrowth ∧
      ∃ c : ℝ, 0 < c ∧ ∀ w : ℤ × ℤ,
        Filter.Tendsto
          (fun r : ℕ ↦ ((triangularLatticeGraph.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
          Filter.atTop (nhds c) :=
  hasSlowGrowth_and_quadratic_of_periodicEquiv connected_triangularLatticeGraph
    (Equiv.prodPUnit (ℤ × ℤ) : ((ℤ × ℤ) × Unit) ≃ (ℤ × ℤ)) triangularTranslateIso
    (fun _ _ _ ↦ rfl)

/-- Closed metric balls in the triangular grid `SimpleGraph.triangularLatticeGraph` ($3^6$) grow
quadratically: there exists `c > 0` such that `|N_r[w]| / r^2 → c` as `r → ∞` for every vertex
`w : ℤ × ℤ`. -/
theorem triangularLatticeGraph_quadratic_ball_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℤ × ℤ,
      Filter.Tendsto
        (fun r : ℕ ↦ ((triangularLatticeGraph.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
        Filter.atTop (nhds c) :=
  triangularLatticeGraph_growth_bundle.2

/-- The triangular grid `SimpleGraph.triangularLatticeGraph` ($3^6$) satisfies
`SimpleGraph.HasSlowGrowth`. -/
theorem triangularLatticeGraph_hasSlowGrowth : triangularLatticeGraph.HasSlowGrowth :=
  triangularLatticeGraph_growth_bundle.1

private lemma hexagonalGrid_growth_bundle :
    hexagonalGrid.HasSlowGrowth ∧
      ∃ c : ℝ, 0 < c ∧ ∀ w : HexagonalVertex,
        Filter.Tendsto
          (fun r : ℕ ↦ ((hexagonalGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
          Filter.atTop (nhds c) :=
  hasSlowGrowth_and_quadratic_of_periodicEquiv connected_hexagonalGrid
    hexagonalPeriodicEquiv hexagonalShiftIso hexagonalPeriodicEquiv_add

/-- Closed metric balls in the hexagonal (honeycomb) grid `PaperLib.SimpleGraph.hexagonalGrid`
($6^3$) grow quadratically: there exists `c > 0` such that `|N_r[w]| / r^2 → c` as `r → ∞` for
every vertex `w : HexagonalVertex`. -/
theorem hexagonalGrid_quadratic_ball_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ w : HexagonalVertex,
      Filter.Tendsto
        (fun r : ℕ ↦ ((hexagonalGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
        Filter.atTop (nhds c) :=
  hexagonalGrid_growth_bundle.2

/-- The hexagonal (honeycomb) grid `PaperLib.SimpleGraph.hexagonalGrid` ($6^3$) satisfies
`SimpleGraph.HasSlowGrowth`. -/
theorem hexagonalGrid_hasSlowGrowth : hexagonalGrid.HasSlowGrowth :=
  hexagonalGrid_growth_bundle.1

private lemma trihexagonalGrid_growth_bundle :
    trihexagonalGrid.HasSlowGrowth ∧
      ∃ c : ℝ, 0 < c ∧ ∀ w : TrihexagonalVertex,
        Filter.Tendsto
          (fun r : ℕ ↦ ((trihexagonalGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
          Filter.atTop (nhds c) :=
  hasSlowGrowth_and_quadratic_of_periodicEquiv connected_trihexagonalGrid
    trihexagonalPeriodicEquiv trihexagonalShiftIso trihexagonalPeriodicEquiv_add

/-- Closed metric balls in the trihexagonal (kagome) grid `PaperLib.SimpleGraph.trihexagonalGrid`
($3.6.3.6$) grow quadratically: there exists `c > 0` such that `|N_r[w]| / r^2 → c` as `r → ∞`
for every vertex `w : TrihexagonalVertex`. -/
theorem trihexagonalGrid_quadratic_ball_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ w : TrihexagonalVertex,
      Filter.Tendsto
        (fun r : ℕ ↦ ((trihexagonalGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
        Filter.atTop (nhds c) :=
  trihexagonalGrid_growth_bundle.2

/-- The trihexagonal (kagome) grid `PaperLib.SimpleGraph.trihexagonalGrid` ($3.6.3.6$) satisfies
`SimpleGraph.HasSlowGrowth`. -/
theorem trihexagonalGrid_hasSlowGrowth : trihexagonalGrid.HasSlowGrowth :=
  trihexagonalGrid_growth_bundle.1

private lemma snubHexagonalGrid_growth_bundle :
    snubHexagonalGrid.HasSlowGrowth ∧
      ∃ c : ℝ, 0 < c ∧ ∀ w : SnubHexagonalVertex,
        Filter.Tendsto
          (fun r : ℕ ↦ ((snubHexagonalGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
          Filter.atTop (nhds c) :=
  hasSlowGrowth_and_quadratic_of_periodicEquiv connected_snubHexagonalGrid
    snubHexagonalPeriodicEquiv snubHexagonalShiftIso snubHexagonalPeriodicEquiv_add

/-- Closed metric balls in the snub hexagonal grid `PaperLib.SimpleGraph.snubHexagonalGrid`
($3^4.6$) grow quadratically: there exists `c > 0` such that `|N_r[w]| / r^2 → c` as `r → ∞` for
every vertex `w : SnubHexagonalVertex`. -/
theorem snubHexagonalGrid_quadratic_ball_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ w : SnubHexagonalVertex,
      Filter.Tendsto
        (fun r : ℕ ↦ ((snubHexagonalGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
        Filter.atTop (nhds c) :=
  snubHexagonalGrid_growth_bundle.2

/-- The snub hexagonal grid `PaperLib.SimpleGraph.snubHexagonalGrid` ($3^4.6$) satisfies
`SimpleGraph.HasSlowGrowth`. -/
theorem snubHexagonalGrid_hasSlowGrowth : snubHexagonalGrid.HasSlowGrowth :=
  snubHexagonalGrid_growth_bundle.1

end TriangularSubgridsGrowth

/-! ### 4. Semiregular Lattice Archimedean Grids ($3^3.4^2$, $3^2.4.3.4$, $3.4.6.4$) -/

section SemiregularGridsGrowth

private lemma elongatedTriangularGrid_growth_bundle :
    elongatedTriangularGrid.HasSlowGrowth ∧
      ∃ c : ℝ, 0 < c ∧ ∀ w : ℤ × ℤ,
        Filter.Tendsto
          (fun r : ℕ ↦ ((elongatedTriangularGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
          Filter.atTop (nhds c) :=
  hasSlowGrowth_and_quadratic_of_periodicEquiv connected_elongatedTriangularGrid
    elongatedPeriodicEquiv (fun d ↦ elongatedTranslateIso d.1 d.2) elongatedPeriodicEquiv_add

/-- Closed metric balls in the elongated triangular grid
`PaperLib.SimpleGraph.elongatedTriangularGrid` ($3^3.4^2$) grow quadratically: there exists
`c > 0` such that `|N_r[w]| / r^2 → c` as `r → ∞` for every vertex `w : ℤ × ℤ`. -/
theorem elongatedTriangularGrid_quadratic_ball_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℤ × ℤ,
      Filter.Tendsto
        (fun r : ℕ ↦ ((elongatedTriangularGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
        Filter.atTop (nhds c) :=
  elongatedTriangularGrid_growth_bundle.2

/-- The elongated triangular grid `PaperLib.SimpleGraph.elongatedTriangularGrid` ($3^3.4^2$)
satisfies `SimpleGraph.HasSlowGrowth`. -/
theorem elongatedTriangularGrid_hasSlowGrowth : elongatedTriangularGrid.HasSlowGrowth :=
  elongatedTriangularGrid_growth_bundle.1

private lemma snubSquareGrid_growth_bundle :
    snubSquareGrid.HasSlowGrowth ∧
      ∃ c : ℝ, 0 < c ∧ ∀ w : ℤ × ℤ,
        Filter.Tendsto
          (fun r : ℕ ↦ ((snubSquareGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
          Filter.atTop (nhds c) :=
  hasSlowGrowth_and_quadratic_of_periodicEquiv connected_snubSquareGrid
    snubSquarePeriodicEquiv (fun d ↦ snubSquareTranslateIso d.1 d.2) snubSquarePeriodicEquiv_add

/-- Closed metric balls in the snub square grid `PaperLib.SimpleGraph.snubSquareGrid`
($3^2.4.3.4$) grow quadratically: there exists `c > 0` such that `|N_r[w]| / r^2 → c` as `r → ∞`
for every vertex `w : ℤ × ℤ`. -/
theorem snubSquareGrid_quadratic_ball_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℤ × ℤ,
      Filter.Tendsto
        (fun r : ℕ ↦ ((snubSquareGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
        Filter.atTop (nhds c) :=
  snubSquareGrid_growth_bundle.2

/-- The snub square grid `PaperLib.SimpleGraph.snubSquareGrid` ($3^2.4.3.4$) satisfies
`SimpleGraph.HasSlowGrowth`. -/
theorem snubSquareGrid_hasSlowGrowth : snubSquareGrid.HasSlowGrowth :=
  snubSquareGrid_growth_bundle.1

private lemma rhombitrihexagonalGrid_growth_bundle :
    rhombitrihexagonalGrid.HasSlowGrowth ∧
      ∃ c : ℝ, 0 < c ∧ ∀ w : (ℤ × ℤ) × Fin 6,
        Filter.Tendsto
          (fun r : ℕ ↦ ((rhombitrihexagonalGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
          Filter.atTop (nhds c) :=
  hasSlowGrowth_and_quadratic_of_translateIso connected_rhombitrihexagonalGrid
    rhombiTranslateIso rhombiTranslateIso_apply

/-- Closed metric balls in the rhombitrihexagonal grid
`PaperLib.SimpleGraph.rhombitrihexagonalGrid` ($3.4.6.4$) grow quadratically: there exists
`c > 0` such that `|N_r[w]| / r^2 → c` as `r → ∞` for every vertex `w : (ℤ × ℤ) × Fin 6`. -/
theorem rhombitrihexagonalGrid_quadratic_ball_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ w : (ℤ × ℤ) × Fin 6,
      Filter.Tendsto
        (fun r : ℕ ↦ ((rhombitrihexagonalGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
        Filter.atTop (nhds c) :=
  rhombitrihexagonalGrid_growth_bundle.2

/-- The rhombitrihexagonal grid `PaperLib.SimpleGraph.rhombitrihexagonalGrid` ($3.4.6.4$)
satisfies `SimpleGraph.HasSlowGrowth`. -/
theorem rhombitrihexagonalGrid_hasSlowGrowth : rhombitrihexagonalGrid.HasSlowGrowth :=
  rhombitrihexagonalGrid_growth_bundle.1

end SemiregularGridsGrowth

/-! ### 5. Truncated Archimedean Grids ($3.12.12$, $4.8.8$, $4.6.12$) and Eleven-Grid Summary -/

section TruncatedGridsAndSummary

private lemma truncatedHexagonalGrid_growth_bundle :
    truncatedHexagonalGrid.HasSlowGrowth ∧
      ∃ c : ℝ, 0 < c ∧ ∀ w : HexagonalVertex × Fin 3,
        Filter.Tendsto
          (fun r : ℕ ↦ ((truncatedHexagonalGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
          Filter.atTop (nhds c) :=
  hasSlowGrowth_and_quadratic_of_periodicEquiv connected_truncatedHexagonalGrid
    truncatedHexagonalPeriodicEquiv truncatedHexagonalShiftIso truncatedHexagonalPeriodicEquiv_add

/-- Closed metric balls in the truncated hexagonal grid
`PaperLib.SimpleGraph.truncatedHexagonalGrid` ($3.12.12$) grow quadratically: there exists
`c > 0` such that `|N_r[w]| / r^2 → c` as `r → ∞` for every vertex
`w : HexagonalVertex × Fin 3`. -/
theorem truncatedHexagonalGrid_quadratic_ball_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ w : HexagonalVertex × Fin 3,
      Filter.Tendsto
        (fun r : ℕ ↦ ((truncatedHexagonalGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
        Filter.atTop (nhds c) :=
  truncatedHexagonalGrid_growth_bundle.2

/-- The truncated hexagonal grid `PaperLib.SimpleGraph.truncatedHexagonalGrid` ($3.12.12$)
satisfies `SimpleGraph.HasSlowGrowth`. -/
theorem truncatedHexagonalGrid_hasSlowGrowth : truncatedHexagonalGrid.HasSlowGrowth :=
  truncatedHexagonalGrid_growth_bundle.1

private lemma truncatedSquareGrid_growth_bundle :
    truncatedSquareGrid.HasSlowGrowth ∧
      ∃ c : ℝ, 0 < c ∧ ∀ w : (ℤ × ℤ) × Fin 4,
        Filter.Tendsto
          (fun r : ℕ ↦ ((truncatedSquareGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
          Filter.atTop (nhds c) :=
  hasSlowGrowth_and_quadratic_of_translateIso connected_truncatedSquareGrid
    truncatedSquareTranslateIso truncatedSquareTranslateIso_apply

/-- Closed metric balls in the truncated square grid `PaperLib.SimpleGraph.truncatedSquareGrid`
($4.8.8$) grow quadratically: there exists `c > 0` such that `|N_r[w]| / r^2 → c` as `r → ∞`
for every vertex `w : (ℤ × ℤ) × Fin 4`. -/
theorem truncatedSquareGrid_quadratic_ball_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ w : (ℤ × ℤ) × Fin 4,
      Filter.Tendsto
        (fun r : ℕ ↦ ((truncatedSquareGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
        Filter.atTop (nhds c) :=
  truncatedSquareGrid_growth_bundle.2

/-- The truncated square grid `PaperLib.SimpleGraph.truncatedSquareGrid` ($4.8.8$) satisfies
`SimpleGraph.HasSlowGrowth`. -/
theorem truncatedSquareGrid_hasSlowGrowth : truncatedSquareGrid.HasSlowGrowth :=
  truncatedSquareGrid_growth_bundle.1

private lemma truncatedTrihexagonalGrid_growth_bundle :
    truncatedTrihexagonalGrid.HasSlowGrowth ∧
      ∃ c : ℝ, 0 < c ∧ ∀ w : (ℤ × ℤ) × Fin 12,
        Filter.Tendsto
          (fun r : ℕ ↦ ((truncatedTrihexagonalGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
          Filter.atTop (nhds c) :=
  hasSlowGrowth_and_quadratic_of_translateIso connected_truncatedTrihexagonalGrid
    truncatedTrihexagonalTranslateIso truncatedTrihexagonalTranslateIso_apply

/-- Closed metric balls in the truncated trihexagonal grid
`PaperLib.SimpleGraph.truncatedTrihexagonalGrid` ($4.6.12$) grow quadratically: there exists
`c > 0` such that `|N_r[w]| / r^2 → c` as `r → ∞` for every vertex
`w : (ℤ × ℤ) × Fin 12`. -/
theorem truncatedTrihexagonalGrid_quadratic_ball_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ w : (ℤ × ℤ) × Fin 12,
      Filter.Tendsto
        (fun r : ℕ ↦ ((truncatedTrihexagonalGrid.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
        Filter.atTop (nhds c) :=
  truncatedTrihexagonalGrid_growth_bundle.2

/-- The truncated trihexagonal grid `PaperLib.SimpleGraph.truncatedTrihexagonalGrid` ($4.6.12$)
satisfies `SimpleGraph.HasSlowGrowth`. -/
theorem truncatedTrihexagonalGrid_hasSlowGrowth : truncatedTrihexagonalGrid.HasSlowGrowth :=
  truncatedTrihexagonalGrid_growth_bundle.1

/-- All eleven Euclidean Archimedean grids ($3^6$, $4^4$, $6^3$, $3.6.3.6$, $3^4.6$, $3^3.4^2$,
$3^2.4.3.4$, $3.4.6.4$, $3.12.12$, $4.8.8$, and $4.6.12$) satisfy both `SimpleGraph.HasSlowGrowth`
and `SimpleGraph.IsClosedTwinFree`. -/
theorem archimedeanGrids_slowGrowth_twinFree :
    (triangularLatticeGraph.HasSlowGrowth ∧ triangularLatticeGraph.IsClosedTwinFree) ∧
      ((intLatticeGraph 2).HasSlowGrowth ∧ (intLatticeGraph 2).IsClosedTwinFree) ∧
      (hexagonalGrid.HasSlowGrowth ∧ hexagonalGrid.IsClosedTwinFree) ∧
      (trihexagonalGrid.HasSlowGrowth ∧ trihexagonalGrid.IsClosedTwinFree) ∧
      (snubHexagonalGrid.HasSlowGrowth ∧ snubHexagonalGrid.IsClosedTwinFree) ∧
      (elongatedTriangularGrid.HasSlowGrowth ∧ elongatedTriangularGrid.IsClosedTwinFree) ∧
      (snubSquareGrid.HasSlowGrowth ∧ snubSquareGrid.IsClosedTwinFree) ∧
      (rhombitrihexagonalGrid.HasSlowGrowth ∧ rhombitrihexagonalGrid.IsClosedTwinFree) ∧
      (truncatedHexagonalGrid.HasSlowGrowth ∧ truncatedHexagonalGrid.IsClosedTwinFree) ∧
      (truncatedSquareGrid.HasSlowGrowth ∧ truncatedSquareGrid.IsClosedTwinFree) ∧
      (truncatedTrihexagonalGrid.HasSlowGrowth ∧ truncatedTrihexagonalGrid.IsClosedTwinFree) :=
  ⟨⟨triangularLatticeGraph_hasSlowGrowth, isClosedTwinFree_triangularLatticeGraph⟩,
    ⟨hasSlowGrowth_intLatticeGraph_two, isClosedTwinFree_intLatticeGraph_two⟩,
    ⟨hexagonalGrid_hasSlowGrowth, isClosedTwinFree_hexagonalGrid⟩,
    ⟨trihexagonalGrid_hasSlowGrowth, isClosedTwinFree_trihexagonalGrid⟩,
    ⟨snubHexagonalGrid_hasSlowGrowth, isClosedTwinFree_snubHexagonalGrid⟩,
    ⟨elongatedTriangularGrid_hasSlowGrowth, isClosedTwinFree_elongatedTriangularGrid⟩,
    ⟨snubSquareGrid_hasSlowGrowth, isClosedTwinFree_snubSquareGrid⟩,
    ⟨rhombitrihexagonalGrid_hasSlowGrowth, isClosedTwinFree_rhombitrihexagonalGrid⟩,
    ⟨truncatedHexagonalGrid_hasSlowGrowth, isClosedTwinFree_truncatedHexagonalGrid⟩,
    ⟨truncatedSquareGrid_hasSlowGrowth, isClosedTwinFree_truncatedSquareGrid⟩,
    ⟨truncatedTrihexagonalGrid_hasSlowGrowth, isClosedTwinFree_truncatedTrihexagonalGrid⟩⟩

end TruncatedGridsAndSummary

end SimpleGraph

end PaperLib
