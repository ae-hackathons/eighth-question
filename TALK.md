## The eighth question

One false answer among 15 items

A test asks whether a group contains any good item. We need to find one good item or say there are none.

Seven questions look sufficient by counting. We proved that the exact minimum is eight.

The number of good items is unknown. Each new question can depend on the answers so far.

https://github.com/ae-hackathons/eighth-question

## The paper leaves adaptive search open

“But there are many related unsolved open question here.”

In Problem 2, Gupta and Katona ask how many adaptive questions guarantee success with at most one lie.

We solved an infinite family of input sizes. The exact answer for arbitrary sizes remains open in this work.

The quotation preserves the published wording. The paper studies questions fixed in advance and asks what changes if they can adapt.

https://link.springer.com/content/pdf/10.1007/s42519-026-00560-9.pdf#page=6

## Try to fool the search

Flip answer 2

Leave items 3 and 12 selected. Step through the questions, then run the rest.

The strategy still finds 12 within eight tests.

Each group is a consecutive range ending at 15. A yes says the largest good label reaches the start of that range.

https://ae-hackathons.github.io/eighth-question/

## Seven questions leave no spare answers

16 cases × 8 answer strings = 128

There are 15 possible single good items and one empty set. Each needs a truthful path and seven possible lie positions.

Seven binary answers give only 128 strings. Every string already has an assigned output.

A pair of good items can reuse a string only when its assigned output names one of the two.

https://github.com/ae-hackathons/eighth-question/blob/main/Game.lean

## Two yes answers force a conflict

The first test must include 8 items

After yes, each included item needs 7 endings and each excluded case needs 1. That fills 64 endings only with an even split.

After another yes, testing only i of those 8 would use 8 + 5i endings. No integer i makes 32.

The second question must include an outside item. It must also omit an inside item, since eight inside items alone would need 48 endings.

https://github.com/ae-hackathons/eighth-question/blob/main/Game.lean

## A pair needs six endings but gets two

Each item alone needs one lie

Choose the omitted inside item and the added outside item. Either alone needs a lie to explain two yes answers. Together they explain both truthfully.

Five questions remain. The pair needs six endings, but only two can name either item. Seven questions fail.

The proof uses all possible adaptive tests. The contradiction does not depend on the strategy in the demo.

https://github.com/ae-hackathons/eighth-question/blob/main/Game.lean

## Eight questions suffice

Search for the largest good label

Use label 0 for an empty set. Keep candidates in order and track whether each has spent its lie. Choose a range that leaves both branches solvable.

Lean checks the four-question base cases and the balancing step for larger searches.

The same argument gives 16 questions for 2,047 items. At odd q of at least seven with (q + 1)(n + 1) equal to 2 to the power q, exactly q + 1 questions suffice and are necessary.

https://github.com/ae-hackathons/eighth-question/blob/main/Strategy.lean

## What we verified

294,912 demo cases passed

Lean checked perfectImpossible and exactFamily using only propext, Classical.choice and Quot.sound.

The demo tested all 32,768 sets with nine settings each. The worst run took eight questions.

The app tests one concrete strategy. The formal lower bound rules out every seven-question strategy. Priority remains unconfirmed.

https://github.com/ae-hackathons/eighth-question/blob/main/checks.txt

