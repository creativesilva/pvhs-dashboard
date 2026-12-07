# Photo Walk Games

Each file in this folder is one photo walk game. The server reads every `.json` file here automatically, and the student store and the Equipment Manager build their screens from it. To make a new game, you only add or edit one file.

## Make a new game

1. Copy `blind-roll-2026.json` to a new name, for example `golden-hour-2027.json`.
2. Change `id` to a new unique id (same as the file name works well). **Never reuse an old id**: rolls are saved per id.
3. Set `periods` (for example `["2", "4"]`) and `teacher` (`"silva"` or `"garcia"`).
4. Edit the text: `title`, `eyebrow`, `lead`, `list_title`, `list_note`, `card_meta`. Each has `en` and `es`.
5. Edit `rounds`. Each round is one throw of the die:
   - `label`: the category name (EN and ES).
   - `die`: `body` and `pips` colors for that round's die.
   - `options`: what the die can pick. `faces` lists the die numbers that pick each option. With 3 options use `[1,2]`, `[3,4]`, `[5,6]`. With 6 options use one face each. With 2 options use `[1,2,3]` and `[4,5,6]`.
   - Each option has `name`, `settings` (any list of label and value pairs), and `tips` (EN and ES lists).
6. `rerolls`: how many second chances each student gets (`0` for none).
7. `open`: `true` lets students roll. Set it to `false` when the walk is over. Finished Capture Lists still show.
8. Older games for the same period: set them to `"open": false` so the new one shows.
9. Push to `main`. Render redeploys in about 2 to 3 minutes.

## Rules the server enforces

- The server rolls the die with a secure random number and saves it **before** answering. A refresh, a second device, or a second tab can never change a roll.
- A second chance replaces that round's roll, even if the new one is worse. It counts against `rerolls`.
- Mr. Silva resets a student in the Equipment Manager (Attendance, that period, the game button). A reset clears rolls and second chances.

## Writing rules

5th grade reading level, separate EN and ES text, no em dashes, and never the words shoot, shooting, shot, or shots. Use capture, photograph, photo, frame, or session.
