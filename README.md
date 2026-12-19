# The eighth question

**Formal proof in Lean 4**

[Slides 9–11](talk.pdf#page=9) explain the proof and show the Lean code for the main steps. The appendix speaker notes contain the full source. The [Lean project](lean-proof.zip) includes the source files, build instructions and verification log. The same ZIP is attached to the PDF.

[Run the demo](https://ae-hackathons.github.io/eighth-question/) · [Speaker notes](TALK.md) · [Slides](talk.pptx) · [Lean and test output](checks.txt)

A test asks whether a chosen group contains any good item. You may choose each group after seeing previous answers. Up to one answer can be false. Find one good item or correctly certify that none exist. The number of good items is unknown.

## What we proved

This is a partial answer to [Gupta and Katona, Problem 2, p. 6](https://link.springer.com/content/pdf/10.1007/s42519-026-00560-9.pdf#page=6). Let n be the item count. If q is odd, q ≥ 7 and (q+1)(n+1) = 2^q, the minimum is exactly q+1 questions. Examples include 15 items in 8 questions and 2,047 items in 16. Taking q = 2^r − 1 for r ≥ 3 gives infinitely many such sizes.

More generally, q questions require (q+1)(n+1) ≤ 2^q. Whenever this inequality holds for q ≥ 7, q+1 questions suffice. Thus only two adjacent depths need consideration when the first feasible counting depth is at least seven. We do not decide between them for every n.

## Why seven fail

[Game.lean](Game.lean) represents the empty case by label 0. A question may never include it. A world is either that label alone or any nonempty set of real items. A depth-d tree has 2^d answer strings. Early stops can be padded with ignored tests. A world with its lie available needs d+1 strings ending in acceptable outputs. A world that already spent its lie needs one.

For 15 items the empty case and singletons use every string since 16 × 8 = 128. Each branch must also be full. After yes each included item needs seven strings and the other cases need one each. That forces eight items in the first test. After another yes the 32 available strings must divide among the singletons. If the new test includes only i items from the first group and no outsiders, that would require 8 + 5i = 32, which is impossible. It cannot include all eight original items either.

Take one omitted inside item and one included outsider. Each alone needs a lie to explain yes twice. Together they need none. Their pair needs six strings but only two strings can output either member. This contradiction applies to arbitrary adaptive strategies. The general proof in perfectImpossible uses the odd divisor obstruction for q−2.

## How eight work

Give items an order. A suffix test asks whether the maximum good label reaches a threshold, with maximum 0 for empty. [Strategy.lean](Strategy.lean) tracks spent, fresh and spent candidates in three consecutive blocks of ranks. A cut sends a fresh candidate on the wrong side to spent, and removes a spent candidate on the wrong side. The proof checks all required four-question base states and balances the remaining weights inductively. [Exact.lean](Exact.lean) combines these arguments in exactFamily. The JS demo finds its own suffix tree for 15 items.

## Originality and scope

[Pelc’s survey, p. 84](https://gwern.net/doc/statistics/order/comparison/2002-pelc.pdf#page=14) describes Spencer’s one-lie comparison bound. Applying it to the maximum already gives an upper bound here. The counting argument for singletons is classical too. Our candidate contribution is the forced mixed pair in the lower bound. We found no matching solution in our search, but priority remains unverified. The model assumes a hard limit on false answers. It does not establish real-world AI monitoring performance.

## Reproduce

Open index.html locally or use the live demo. With Node.js, Lean 4.19.0 and Lake installed, run the following in the repository.

```sh
node test.js
lake update
lake exe cache get
lake build
```

The JavaScript tests enumerate the demo inputs. The Lean proof covers arbitrary adaptive strategies in the stated family. The checked declarations use only propext, Classical.choice and Quot.sound. See checks.txt for the local compiler output using a cached mathlib v4.19.0.

## General calculation

The [exact finite solver](METHOD.md) handles arbitrary input sizes, target counts and lie budgets. Lean proves its correctness and minimality. It is exponential and practical only on small inputs. The demo and family proofs above are independent of this solver.
